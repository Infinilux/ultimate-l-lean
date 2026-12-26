import UltimateL_WoodinGHPackSuccessor

/-! An injection of omega times a power set into that same power set.
The non-natural part stays fixed. Two disjoint families of digits store
the row number and the natural part of the old value. -/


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

set_predicate GhPackDigit / ghPackDigit_m (w f g o d i v t) in M :=
  ⟪(t ∉ w ∧ t ∈ v) ∨ (t ∈ w ∧ ((rd_entry0_sat_l(t,o,f) ∧ rd_entry0_sat_l(t,i,g)) ∨
    (rd_entry0_sat_l(t,d,f) ∧ ∃ j ∈ w, rd_entry0_sat_l(t,j,g) ∧ j ∈ v)))⟫

theorem gh_pack_digit_delta {n} (w f g o d i v t : Term n) :
    (ghPackDigit_m w f g o d i v t).IsDelta0 :=
  .disj (.conj (.neg (.mem _ _)) (.mem _ _))
    (.conj (.mem _ _) (.disj (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))
      (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))))))

set_predicate GhPackTag / ghPackTag_m (w X f g o d i v p) in M :=
  ⟪∀ t ∈ X, t ∈ p ↔ GhPackDigit(w,f,g,o,d,i,v,t)⟫

theorem gh_pack_tag_delta {n} (w X f g o d i v p : Term n) :
    (ghPackTag_m w X f g o d i v p).IsDelta0 :=
  .forallMem _ (.iff (.mem _ _) (gh_pack_digit_delta ..))

variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g) (wx : M.MemberSubset w X)
    (ow : M.mem o w) (dw : M.mem d w) (ne : o ≠ d)

include hw idx wx ow ne in
theorem gh_pack_mark (iw : M.mem i w)
    (tag : GhPackTag (M:=M) w X f g o d i v p)
    (other : GhPackTag (M:=M) w X f g o d j v' p) : i = j := by
  obtain ⟨k,pr⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem ow) ((hw.isOrdinal K).mem iw)
  have kw := oc_pair_natural_l J Z hw ow iw pr
  obtain ⟨ko,ki⟩ := (idx.read k o i).mpr ⟨ow,iw,pr⟩
  have kp := (tag k (wx k kw)).mpr (.inr ⟨kw,.inl ⟨ko,ki⟩⟩)
  rcases (other k (wx k kw)).mp kp with ⟨no,_⟩|⟨_,⟨_,kj⟩|⟨kd,_⟩⟩
  · exact (no kw).elim
  · exact (fn0_function_l K idx.snd).1.2 _ _ _ ki kj
  exact (ne ((fn0_function_l K idx.fst).1.2 _ _ _ ko kd)).elim

include hw idx wx dw ne in
theorem gh_pack_extract (tag : GhPackTag (M:=M) w X f g o d i v p)
    (other : GhPackTag (M:=M) w X f g o d j v' p) (vx : M.MemberSubset v X) :
    M.MemberSubset v v' := by
  intro t tv
  by_cases tw : M.mem t w
  · obtain ⟨k,pr⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem dw) ((hw.isOrdinal K).mem tw)
    have kw := oc_pair_natural_l J Z hw dw tw pr
    obtain ⟨kd,kt⟩ := (idx.read k d t).mpr ⟨dw,tw,pr⟩
    have kp := (tag k (wx k kw)).mpr (.inr ⟨kw,.inr ⟨kd,t,tw,kt,tv⟩⟩)
    rcases (other k (wx k kw)).mp kp with ⟨no,_⟩|⟨_,⟨ko,_⟩|⟨_,u,_,ku,uv⟩⟩
    · exact (no kw).elim
    · exact (ne ((fn0_function_l K idx.fst).1.2 _ _ _ ko kd)).elim
    exact (fn0_function_l K idx.snd).1.2 _ _ _ ku kt ▸ uv
  have kp := (tag t (vx t tv)).mpr (.inl ⟨tw,tv⟩)
  exact (((other t (vx t tv)).mp kp).resolve_right fun h => tw h.1).2

#print axioms gh_pack_digit_delta
#print axioms gh_pack_tag_delta
#print axioms gh_pack_mark
#print axioms gh_pack_extract
end UltimateL.Intro.RankMarker
