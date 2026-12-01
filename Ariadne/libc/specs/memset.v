(* Ariadne: memset on n cells of unsigned char (libc/ariadne/memset.c,
   Ariadne's own, verified; owner, 2026-11-30): each cell ends up holding
   (unsigned char)c, and dest is returned. *)
Definition memset_spec :=
 DECLARE _memset
  WITH sh : share, dest : val, c : Z, n : Z
  PRE [ tptr tvoid, tint, size_t ]
    PROP (writable_share sh; Int.min_signed <= c <= Int.max_signed;
          0 <= n <= Ptrofs.max_unsigned)
    PARAMS (dest; Vint (Int.repr c); Vptrofs (Ptrofs.repr n))
    SEP (data_at_ sh (tarray tuchar n) dest)
  POST [ tptr tvoid ]
    PROP ()
    RETURN (dest)
    SEP (data_at sh (tarray tuchar n) (Zrepeat (Vubyte (Byte.repr c)) n) dest).
