import UltimateL_WoodinGHPackDigit

/-! Bounded predicates for storing the membership table as a subset of
the predecessor rank and for reconstructing the original function. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

variable {D L P W V β f g y u l m d : M.Domain}

variable {o h k c a' r' v' i' j' : M.Domain}

set_predicate GhPackStore / ghPackStore_m (w X f g o d F p) in M :=
  ⟪∃ i ∈ w, ∃ y ∈ X, rd_entry0_sat_l(i,y,F) ∧ ∃ v ∈ y, GhPackTag(w,X,f,g,o,d,i,v,p)⟫

theorem gh_pack_store_delta {n} (w X f g o d F p : Term n) :
    (ghPackStore_m w X f g o d F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _ (gh_pack_tag_delta ..))))

set_predicate GhPackValue / ghPackValue_m (w X f g o d H p) in M :=
  ⟪∃ i ∈ w, ∃ y ∈ X, kpair0_sat_l(p,i,y) ∧
    ∀ v ∈ X, v ∈ y ↔ ∃ t ∈ H, GhPackTag(w,X,f,g,o,d,i,v,t)⟫

theorem gh_pack_value_delta {n} (w X f g o d H p : Term n) :
    (ghPackValue_m w X f g o d H p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.forallMem _
    (.iff (.mem _ _) (.existsMem _ (gh_pack_tag_delta ..))))))

variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (wx : M.MemberSubset w X)
    (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)
    (tx : M.TransitiveSet X) (ff : M.IsSetFunctionFromTo J F w X)
    (tags : ∀ i, M.mem i w → ∀ v, M.mem v V →
      ∃ t, M.mem t V ∧ GhPackTag (M:=M) w X f g o d i v t)
    (sub : ∀ y, M.mem y X → M.MemberSubset y V)
    (code : ∀ t, M.mem t H ↔ M.mem t V ∧ GhPackStore (M:=M) w X f g o d F t)

include hw idx wx ow dw ne tx ff tags sub code in
set_option maxHeartbeats 1500000 in
theorem gh_pack_value_row (iy : Rd_entry_d i y F) (vx : M.mem v X) :
    M.mem v y ↔ ∃ t, M.mem t H ∧ GhPackTag (M:=M) w X f g o d i v t := by
  have iw := ff.input_mem_of_pairMember iy
  have yx := ff.output_mem_of_pairMember iy
  constructor
  · intro vy
    obtain ⟨t,tv,tag⟩ := tags i iw v (sub y yx v vy)
    exact ⟨t,(code t).mpr ⟨tv,i,iw,y,yx,iy,v,vy,tag⟩,tag⟩
  rintro ⟨t,th,tag⟩
  obtain ⟨_,j,_,u,_,ju,r,ru,other⟩ := (code t).mp th
  have ij := gh_pack_mark Z hw idx wx ow ne iw tag other
  subst j
  have yu := ff.1.2 _ _ _ iy ju
  subst u
  have rx := tx y yx r ru
  have eq : r = v := Z.1.eq_of_same_members _ _ fun z =>
    ⟨gh_pack_extract Z hw idx wx dw ne other tag (tx r rx) z,
      gh_pack_extract Z hw idx wx dw ne tag other (tx v vx) z⟩
  exact eq ▸ ru

#print axioms gh_pack_store_delta
#print axioms gh_pack_value_delta
#print axioms gh_pack_value_row
end UltimateL.Intro.RankMarker
