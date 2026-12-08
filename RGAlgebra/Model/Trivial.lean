import RGAlgebra.Tests

/-!
# The trivial model

The one-point lattice satisfies every axiom, so the axioms are consistent. This is a sanity
check only; a trace model is future work.
-/

namespace RGAlgebra

instance : RelyGuaranteeAlgebra Unit where
  seq _ _ := ()
  par _ _ := ()
  conj _ _ := ()
  nil := ()
  skip := ()
  chaos := ()
  seq_assoc _ _ _ := rfl
  nil_seq _ := rfl
  seq_nil _ := rfl
  sSup_seq _ _ := rfl
  seq_sSup _ _ _ := rfl
  abort_seq _ := rfl
  abort_par _ := rfl
  par_assoc _ _ _ := rfl
  par_comm _ _ := rfl
  skip_par _ := rfl
  par_sSup _ _ _ := rfl
  conj_assoc _ _ _ := rfl
  conj_comm _ _ := rfl
  conj_idem _ := rfl
  chaos_conj _ := rfl
  conj_sSup _ _ _ := rfl
  conj_abort _ := rfl
  seq_par_exchange _ _ _ _ := le_rfl
  seq_conj_exchange _ _ _ _ := le_rfl
  par_conj_exchange _ _ _ _ := le_rfl

instance : Tests Unit Prop where
  test _ := ()
  test_sSup _ := rfl
  test_top := rfl
  test_seq _ _ := rfl
  test_seq_par _ _ _ := rfl
  test_seq_conj _ _ _ := rfl

end RGAlgebra
