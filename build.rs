// Build script: run LALRPOP over src/*.lalrpop (DESIGN-BRIEF §3.7 — LALRPOP is
// the parser of record; there is no fallback parser).
fn main() {
    if let Err(e) = lalrpop::process_root() {
        eprintln!("ml8: LALRPOP grammar processing failed: {e}");
        std::process::exit(1);
    }
}
