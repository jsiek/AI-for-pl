## Since the previous run (owner-approved 2026-12-07)

Your previous run's two C blockers are fixed in `clox_full.c`:

* **Fix 11:** every function with no parameters is declared and
  defined with `(void)`: `static void expression(void);`,
  `void initVM(void);`, `Value* pop(void);`, ...  No call is
  `cc_unproto` any more, so specs for `expression`, `statement`,
  `declaration`, `initVM`, `freeVM`, `pop`, `freeObjects`, `newFunction`
  and their callers can now be proved.
* **Fix 12:** `clockNative` is `NUMBER_VAL(result, clock_seconds());`
  and the trusted `double clock_seconds(void)` replaces `clock` in
  `spec_clox.v` (`clock_seconds_spec`, `body_clock_seconds`; it returns
  some `double`).  `clock_spec` and `body_clock` are gone: replace them
  in your `Gprog` and `prog_correct`.

Your previous files are here; `clox_full.v` changed (the function
types above), so rebuild them first and repair what breaks.  Then work
on the open bodies, giving each a spec that owns the memory its body
reads.
