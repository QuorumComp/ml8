use crate::emit::frame::{fmt16, VRef};
use crate::emit::layout::ValueClass;
use crate::emit::EmitError;
use crate::emit::Emitter;

impl<'p> Emitter<'p> {
    // -- conversion functions ----------------------------------------------------------

    /// Emit `ml8_builtin_{name}` for a conversion used as a value (the stage
    /// wrappers call these directly — the M5-compiled stdlib must match the
    /// same labels).
    pub(super) fn emit_conversion_fn(
        &mut self,
        from: crate::core::CoreScalar,
        to: crate::core::CoreScalar,
    ) -> Result<(), EmitError> {
        // Find the builtin carrying these endpoints (its label is the
        // interface — first match in creation order, deterministic).
        let mut label = None;
        for b in &self.prog.builtins {
            if b.conv == Some((from, to)) {
                label = Some(b.label.clone());
                break;
            }
        }
        let label = label.unwrap_or_else(|| {
            format!("ml8_builtin_{}_to_{}", from.name(), to.name())
        });
        let from_cells = match from {
            crate::core::CoreScalar::Int(crate::core::IntTy::I32 | crate::core::IntTy::U32) => 2,
            _ => 1,
        };
        let to_d = matches!(to, crate::core::CoreScalar::Int(crate::core::IntTy::I32 | crate::core::IntTy::U32));
        self.comment(&format!("{label}: flat conversion {} -> {} (value-use target)", from.name(), to.name()));
        // Reserved: 2 locals when the target is 32-bit (the dst pair).
        self.begin_routine(&label, if to_d { 2 } else { 0 }, from_cells, false);
        let src = if from_cells == 2 {
            VRef::Pair32(self.rparam(0))
        } else {
            VRef::Slot(self.rparam(0))
        };
        let res = self.convert_seq(&src, from, to)?;
        let class = if to_d {
            ValueClass::Double
        } else if matches!(to, crate::core::CoreScalar::Char)
            || matches!(to, crate::core::CoreScalar::Int(crate::core::IntTy::I8 | crate::core::IntTy::U8))
        {
            ValueClass::Byte
        } else {
            ValueClass::Word
        };
        self.emit_epilogue(class, &res)?;
        self.ctx = None;
        self.blank();
        Ok(())
    }

    /// Load the word at [slot + off] into FT (slot holds a pointer).
    pub(super) fn load_at_off(&mut self, s: u16, off: u16) {
        self.il(2, format!("\tpick\tde,{}", s));
        self.il(1, "\tld\tft,de");
        self.il(4, format!("\tadd\tft,{}", fmt16(off)));
        self.load_word_ft(); // K5: general-pair borrow load
    }
}
