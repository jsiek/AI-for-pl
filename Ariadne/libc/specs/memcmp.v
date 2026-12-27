(* Ariadne: compare n bytes of two readable arrays (clox's
   tableFindString compares a key's chars with a token's).  The result is
   zero exactly if the bytes are equal, as strcmp_spec's. *)
Definition memcmp_spec :=
 DECLARE _memcmp
  WITH sh1 : share, sh2 : share, p1 : val, p2 : val, n : Z,
       b1 : list byte, b2 : list byte
  PRE [ tptr tvoid, tptr tvoid, size_t ]
    PROP (readable_share sh1; readable_share sh2;
          Zlength b1 = n; Zlength b2 = n; n <= Ptrofs.max_unsigned)
    PARAMS (p1; p2; Vptrofs (Ptrofs.repr n))
    SEP (data_at sh1 (tarray tschar n) (map Vbyte b1) p1;
         data_at sh2 (tarray tschar n) (map Vbyte b2) p2)
  POST [ tint ] EX i : int,
    PROP (if Int.eq_dec i Int.zero then b1 = b2 else b1 <> b2)
    RETURN (Vint i)
    SEP (data_at sh1 (tarray tschar n) (map Vbyte b1) p1;
         data_at sh2 (tarray tschar n) (map Vbyte b2) p2).
