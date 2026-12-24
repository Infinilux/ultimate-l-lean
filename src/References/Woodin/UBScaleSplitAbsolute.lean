import UBScaleSplitPacked
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}}
variable (C : M.Models ZFC) (W : N.Models ZF) (e : CheckedMap M N)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
theorem split_packed_comparison_checked_absolute {w a L Y F S n f g r : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w)) (oL : M.IsOrdinal L)
    (prod : M.IsCartesianProduct I Y w L) (fs : Fseq_space_d I w Y F) (tree : Tree_d F S)
    (fields : ScaleFields a L Y F S n f g) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (rf : Fn0_d w w r) : SplitPackedComparison Z w a r ↔ SplitPackedComparison W (e.map w) (e.map a) (e.map r) := by
  obtain ⟨x,y,dec⟩ := split_decode_exists Z ff gf rf
  have ff' := fn0_of_function_l (ZF.modelsKP W) (checked_function Z W e (fn0_function_l (ZF.modelsKP Z) ff))
  have gf' := fn0_of_function_l (ZF.modelsKP W) (checked_function Z W e (fn0_function_l (ZF.modelsKP Z) gf))
  exact (split_packed_comparison_read Z fields ff gf dec).trans
    ((scale_comparison_checked_absolute W e C hw hw' oL prod fs tree
      (fn0_function_l (ZF.modelsKP Z) dec.2.1) (fn0_function_l (ZF.modelsKP Z) dec.2.2.1)).trans
     (split_packed_comparison_read W (scale_fields_checked e fields) ff' gf'
      (split_decode_checked Z W e dec)).symm)

#print axioms split_packed_comparison_checked_absolute
end UltimateL.HODSeat.UBScaleSource
