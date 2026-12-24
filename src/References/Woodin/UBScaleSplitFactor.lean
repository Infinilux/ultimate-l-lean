import UBScaleSplitTower
import UBScaleSteelPairProbe
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N V : Structure.{u}} (C : M.Models ZFC) (CN : N.Models ZFC) (W : V.Models ZF)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "ZN" => ZFC.models_zf_l CN
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
variable (k : CheckedMap M N) (e : CheckedMap M V) (l : CheckedMap N V)
include C CN W in
theorem split_packed_factor_correct (comm : ∀ a, l.map (k.map a)=e.map a)
    {w a L Y F S n f g : M.Domain}
    (hw : M.IsOmega w) (oL : M.IsOrdinal L)
    (prod : M.IsCartesianProduct I Y w L) (fs : Fseq_space_d I w Y F) (tree : Tree_d F S)
    (fields : ScaleFields a L Y F S n f g) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    {r : N.Domain} (rf : Fn0_d (k.map w) (k.map w) r) :
    Formula.satisfies (⟨fun i=>[k.map w,k.map a,r].get i,fun _=>k.map w⟩ : Env N 3) split_packed_query ↔
      Formula.satisfies (⟨fun i=>[e.map w,e.map a,l.map r].get i,fun _=>e.map w⟩ : Env V 3) split_packed_query := by
  have hwN := image_omega_kp_l k.map k.inj k.full Z (ZF.modelsKP ZN) hw
  have hwV := image_omega_kp_l l.map l.inj l.full ZN (ZF.modelsKP W) hwN
  have oLN := (checked_ordinal Z ZN k L).mp oL
  have prodN := image_product_l (hEN:=ZN.1) (hPN:=KP.exists_pair (ZF.modelsKP ZN)) k.map k.inj k.full prod
  have fsN := image_fseq_l Z ZN k.map k.inj k.full hw hwN fs
  have treeN := image_tree_l k.map k.inj k.full tree
  have fieldsN := scale_fields_checked k fields
  have ffN := fn0_of_function_l (ZF.modelsKP ZN) (checked_function Z ZN k (fn0_function_l (ZF.modelsKP Z) ff))
  have gfN := fn0_of_function_l (ZF.modelsKP ZN) (checked_function Z ZN k (fn0_function_l (ZF.modelsKP Z) gf))
  have h := split_packed_comparison_checked_absolute CN W l hwN hwV oLN prodN fsN treeN fieldsN ffN gfN rf
  rw [comm w,comm a] at h
  exact (split_packed_query_truth ZN _ _ _).trans (h.trans (split_packed_query_truth W _ _ _).symm)
#print axioms split_packed_factor_correct
end UltimateL.HODSeat.UBScaleSource
