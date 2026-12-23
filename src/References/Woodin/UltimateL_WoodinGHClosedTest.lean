import UltimateL_WoodinGHGuardRelation

/-! Closed tests on two real variables. The modulus and the
approximating words belong to the model, including at nonstandard lengths. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R I n m x y s : M.Domain} (real : Baire_d J w R) (idx : Fseq_space_d J w w I)

def GhNear (n x y : M.Domain) : Prop :=
  ∀ i, M.mem i n → ∀ v, Rd_entry_d i v x ↔ Rd_entry_d i v y

theorem gh_near_down (nm : M.MemberSubset n m) (p : GhNear (M := M) m x y) :
    GhNear (M := M) n x y := fun i h => p i (nm i h)

include Z in
theorem gh_near_prefix (sf : Fn0_d n w s) (xf : Fn0_d w w x) (yf : Fn0_d w w y)
    (sx : M.MemberSubset s x) (sy : M.MemberSubset s y) : GhNear (M := M) n x y := by
  have sub {a} (af : Fn0_d w w a) (sa : M.MemberSubset s a) :=
    (ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K af).1).mpr sa
  intro i h v
  have law {a} (af : Fn0_d w w a) (sa : M.MemberSubset s a) :
      Rd_entry_d i v s ↔ Rd_entry_d i v a :=
    ((sub af sa).2 i v).trans ⟨And.right,fun e => ⟨h,e⟩⟩
  exact (law xf sx).symm.trans (law yf sy)

def GhPairClosed (w : M.Domain) (P : M.Domain → M.Domain → Prop) : Prop :=
  ∀ x y, Fn0_d w w x → Fn0_d w w y →
    (∀ n, M.mem n w → ∃ u v, Fn0_d w w u ∧ Fn0_d w w v ∧
      GhNear (M := M) n x u ∧ GhNear (M := M) n y v ∧ P u v) → P x y

include real idx in
theorem gh_closed_test {H : M.Domain} (oh : Od_d H) {P : M.Domain → M.Domain → Prop}
    (read : ∀ x y, Fn0_d w w x → Fn0_d w w y → (Rd_entry_d x y H ↔ P x y))
    (cl : GhPairClosed (M := M) w P) :
    ∃ B, Od_d B ∧ ∀ x y, Fn0_d w w x → Fn0_d w w y →
      (GhClosedPair (M := M) w B x y ↔ P x y) := by
  obtain ⟨B,ob,b⟩ := gh_compatible Z real idx oh
  refine ⟨B,ob,?_⟩
  intro x y xf yf
  constructor
  · intro h
    apply cl x y xf yf
    intro n nw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K xf) nw
    obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K yf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    have ty := (ds_restrict_iff_l J tf (fn0_function_l K yf).1).mp tc
    have sn := fn0_of_function_l K sf
    have tn := fn0_of_function_l K tf
    obtain ⟨u,ur,v,vr,su,tv,uv⟩ := ((b s t).mp (h n s t nw sn sx tn ty)).2.2
    have uf := fn0_of_function_l K ((real.2 u).mp ur)
    have vf := fn0_of_function_l K ((real.2 v).mp vr)
    exact ⟨u,v,uf,vf,gh_near_prefix Z sn xf uf sx su,gh_near_prefix Z tn yf vf ty tv,
      (read u v uf vf).mp uv⟩
  · intro h n s t nw sf sx tf ty
    exact (b s t).mpr ⟨(idx s).mpr ⟨n,nw,fn0_function_l K sf⟩,
      (idx t).mpr ⟨n,nw,fn0_function_l K tf⟩,x,(real.2 x).mpr (fn0_function_l K xf),
      y,(real.2 y).mpr (fn0_function_l K yf),sx,ty,(read x y xf yf).mpr h⟩

#print axioms gh_near_down
#print axioms gh_near_prefix
#print axioms gh_closed_test
end UltimateL.Intro.RankMarker
