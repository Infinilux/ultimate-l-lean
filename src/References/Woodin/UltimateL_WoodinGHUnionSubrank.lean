import UltimateL_WoodinGHUnionWadgeTheta

/-! Compare a ranked downward closed family with the ambient Wadge ordering by the least incorrect internal ordinal. No external well-foundedness is used. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (rw : RankedWadge (D:=M) w R Q α G)
variable (semi : UnaryWadgeSemilinearity (D:=M) w R)

def GhUnionSubrank (w R P β F : M.Domain) : Prop :=
  (∀ A, M.mem A P → M.MemberSubset A R) ∧
  (∀ A, M.mem A P → ∃ i, M.mem i β ∧ Rd_entry_d A i F) ∧
  (∀ i, M.mem i β → ∃ A, M.mem A P ∧ Rd_entry_d A i F) ∧
  ∀ A, M.mem A P → ∀ B, M.mem B P → ∀ i, M.mem i β → ∀ j, M.mem j β →
    Rd_entry_d A i F → Rd_entry_d B j F → (WadgeStrict (D:=M) w R A B ↔ M.mem i j)

variable (ob : M.IsOrdinal β) (sub : GhUnionSubrank (M:=M) w R P β F)
    (down : ∀ A, M.mem A P → ∀ B, M.MemberSubset B R → ¬ WadgeStrict w R A B → M.mem B P)

include Z rw ob sub down in
set_option maxHeartbeats 3200000 in
theorem gh_union_subrank_agrees (ib : M.mem i β) (ap : M.mem A P) (ai : Rd_entry_d A i F) :
    Rd_entry_d A i G := by
  obtain ⟨pow,oa,gn,onto,cmp⟩ := rw
  obtain ⟨family,fn,sur,rel⟩ := sub
  have lift {X} (xp : M.mem X P) := (pow _).mpr (family _ xp)
  obtainₛ E,bad := ⟪k ∈ β | ∃ X ∈ P, rd_entry0_sat_l(X,k,F) ∧ ¬ rd_entry0_sat_l(X,k,G)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨k,ke,mn⟩ := KP.mem_minimal_exists_d K ⟨i,(bad i).mpr ⟨ib,A,ap,ai,no⟩⟩
  obtain ⟨kb,X,xp,xk,miss⟩ := (bad k).mp ke
  have agree {l Y} (lk : M.mem l k) (yp : M.mem Y P) (yl : Rd_entry_d Y l F) :
      Rd_entry_d Y l G :=
    Classical.byContradiction fun fail =>
      mn l ((bad l).mpr ⟨ob.transitive k kb l lk,Y,yp,yl,fail⟩) lk
  have xq := lift xp
  obtain ⟨j,ja,xj⟩ := gn.2.1 X xq
  have eq : k = j := by
    apply Z.1.eq_of_same_members
    intro l
    constructor
    · intro lk
      have lb := ob.transitive _ kb _ lk
      obtain ⟨Y,yp,yl⟩ := sur _ lb
      have gl := agree lk yp yl
      exact (cmp _ (lift yp) _ xq _ (gn.bound_l gl).2 _ ja gl xj).mp
        ((rel _ yp _ xp _ lb _ kb yl xk).mpr lk)
    intro lj
    have la := oa.transitive _ ja _ lj
    obtain ⟨Y,yq,yl⟩ := onto _ la
    have strict := (cmp _ yq _ xq _ la _ ja yl xj).mpr lj
    have yp := down _ xp _ ((pow _).mp yq) (fun h => strict.2 h.1)
    obtain ⟨n,nb,yn⟩ := fn _ yp
    have nk := (rel _ yp _ xp _ nb _ kb yn xk).mp strict
    have en := (fn0_function_l K gn).1.2 _ _ _ (agree nk yp yn) yl
    exact en ▸ nk
  exact miss (eq.symm ▸ xj)

include Z rw ob sub down in
theorem gh_union_subrank_cut (hb : Rd_entry_d B ρ G) :
    M.mem B P ↔ M.mem ρ β := by
  have fixed {i A} (ib : M.mem i β) (ap : M.mem A P) (ai : Rd_entry_d A i F) :=
    gh_union_subrank_agrees Z rw ob sub down ib ap ai
  have fn := (fn0_function_l K rw.2.2.1).1.2
  constructor
  · intro bp
    obtain ⟨i,ib,bi⟩ := sub.2.1 B bp
    exact fn _ _ _ (fixed ib bp bi) hb ▸ ib
  intro rb
  obtain ⟨A,ap,ar⟩ := sub.2.2.1 _ rb
  have ag := fixed rb ap ar
  obtain ⟨bq,ra⟩ := rw.2.2.1.bound_l hb
  refine down A ap B ((rw.1 B).mp bq) (fun strict => KP.mem_irrefl_d K ρ ?_)
  exact (rw.2.2.2.2 _ (rw.2.2.1.bound_l ag).1 _ bq _ ra _ ra ag hb).mp strict

#print axioms gh_union_subrank_agrees
#print axioms gh_union_subrank_cut
end UltimateL.Intro.RankMarker
