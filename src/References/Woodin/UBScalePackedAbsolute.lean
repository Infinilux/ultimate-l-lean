import UBScaleComparisonPacked
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Stationary Pmax
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M N : Structure.{u}}
variable (C : M.Models ZFC) (W : N.Models ZF) (e : CheckedMap M N)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
theorem packed_comparison_checked_absolute {w a L Y F S n f g r : M.Domain}
    (hw : M.IsOmega w) (hw' : N.IsOmega (e.map w)) (oL : M.IsOrdinal L)
    (prod : M.IsCartesianProduct I Y w L) (fs : Fseq_space_d I w Y F) (tree : Tree_d F S)
    (fields : ScaleFields a L Y F S n f g) (ff : Fn0_d w w f) (gf : Fn0_d w w g)
    (rf : Fn0_d w w r) : PackedComparison Z w a r ↔ PackedComparison W (e.map w) (e.map a) (e.map r) := by
  obtain ⟨x,y,dec⟩ := scale_decode_exists Z ff gf rf
  have ff' := fn0_of_function_l (ZF.modelsKP W) (checked_function Z W e (fn0_function_l (ZF.modelsKP Z) ff))
  have gf' := fn0_of_function_l (ZF.modelsKP W) (checked_function Z W e (fn0_function_l (ZF.modelsKP Z) gf))
  exact (packed_comparison_read Z fields ff gf dec).trans
    ((scale_comparison_checked_absolute W e C hw hw' oL prod fs tree
      (fn0_function_l (ZF.modelsKP Z) dec.2.1) (fn0_function_l (ZF.modelsKP Z) dec.2.2.1)).trans
     (packed_comparison_read W (scale_fields_checked e fields) ff' gf'
      (scale_decode_checked Z W e dec)).symm)
section Elementary
variable (Z₀ : M.Models ZF) (W₀ : N.Models ZF) (h : M.Domain → N.Domain) (el : ModelElementary h)
include Z₀ W₀ el in
theorem scale_fields_elementary {a L Y F S n f g : M.Domain} (p : ScaleFields a L Y F S n f g) :
    ScaleFields (h a) (h L) (h Y) (h F) (h S) (h n) (h f) (h g) := by
  let ρ : Env M 8 := ⟨fun i=>[a,L,Y,F,S,n,f,g].get i,fun _=>a⟩
  let φ := scaleFields_m (.bound (0:Fin 8)) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7)
  have cl : φ.FreeClosed := by apply scaleFields_m_freeClosed <;> rfl
  exact (scaleFields_sat_l W₀.1 (image_env_l h ρ) ..).mp
    ((el φ cl ρ).mp ((scaleFields_sat_l Z₀.1 ρ ..).mpr p))
include Z₀ W₀ el in
theorem scale_fn_elementary {w f : M.Domain} (p : Fn0_d w w f) : Fn0_d (h w) (h w) (h f) := by
  let ρ : Env M 2 := ⟨fun i=>[w,f].get i,fun _=>w⟩
  let φ := fn0_m (.bound (0:Fin 2)) (.bound 0) (.bound 1)
  have cl : φ.FreeClosed := by apply fn0_m_freeClosed <;> rfl
  exact (fn0_sat_l W₀.1 (image_env_l h ρ) ..).mp ((el φ cl ρ).mp ((fn0_sat_l Z₀.1 ρ ..).mpr p))
include Z₀ W₀ el in
theorem scale_entry_elementary {i x f : M.Domain} (p : Rd_entry_d i x f) : Rd_entry_d (h i) (h x) (h f) := by
  let ρ : Env M 3 := ⟨fun t=>[i,x,f].get t,fun _=>i⟩
  let φ := rd_entry0_m (.bound (0:Fin 3)) (.bound 1) (.bound 2)
  have cl : φ.FreeClosed := by apply rd_entry0_m_freeClosed <;> rfl
  exact (rd_entry0_sat_l W₀.1 (image_env_l h ρ) ..).mp ((el φ cl ρ).mp ((rd_entry0_sat_l Z₀.1 ρ ..).mpr p))
end Elementary
include C in
theorem fixed_real_from_fixed_digits {V : Structure.{u}} (ZN : N.Models ZF) (ZE : V.Models ZF)
    (h : M.Domain → N.Domain) (el : ModelElementary h)
    (j : CheckedMap N V) (k : CheckedMap M V) {w f : M.Domain}
    (fixw : j.map (h w)=k.map w) (fixn : ∀ i, M.mem i w → j.map (h i)=k.map i)
    (ff : Fn0_d w w f) : j.map (h f)=k.map f := by
  have fN := scale_fn_elementary Z ZN h el ff
  have fV := fn0_of_function_l (ZF.modelsKP ZE) (checked_function ZN ZE j (fn0_function_l (ZF.modelsKP ZN) fN))
  have fK := fn0_of_function_l (ZF.modelsKP ZE) (checked_function Z ZE k (fn0_function_l (ZF.modelsKP Z) ff))
  rw [fixw] at fV
  apply fV.ext_l ZE.1 fK
  intro a aw
  obtain ⟨i,iw,rfl⟩ := (k.full w a).mp aw
  obtain ⟨b,bw,ib⟩ := ff.2.1 i iw
  have eN := scale_entry_elementary Z ZN h el ib
  have eV := (checked_rd_iff ZN ZE j (h i) (h b) (h f)).mp eN
  rw [fixn i iw,fixn b bw] at eV
  exact ⟨k.map b,eV,(checked_rd_iff Z ZE k i b f).mp ib⟩
#print axioms packed_comparison_checked_absolute
#print axioms scale_fields_elementary
#print axioms fixed_real_from_fixed_digits
end UltimateL.HODSeat.UBScaleSource
