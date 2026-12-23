import UltimateL_WoodinGHUnionHereditary

/-! Taking the ordinal part of an SCS quotient preserves membership in the union. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}


def GhUnionTrans (R P a : M.Domain) : Prop :=
  ∀ b, M.mem b R → Rd_entry_d b a P → ∀ c, M.mem c R → Rd_entry_d c b P → Rd_entry_d c a P

def GhUnionOrd (R P a : M.Domain) : Prop :=
  GhUnionTrans (M:=M) R P a ∧ ∀ b, M.mem b R → Rd_entry_d b a P → GhUnionTrans (M:=M) R P b

include real ad dc th in
theorem gh_union_trans_pc (edge : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P))
    {u} (nu : GhRealName (M:=M) w u) :
    GhPointclass Z w R θ (fun x => GhUnionTrans (M:=M) R P (u x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have lift {v} (n : GhRealName (M:=M) w v) := gh_real_comp Z real n co.1
  unfold GhUnionTrans
  apply gh_pc_all Z real ad dc th co
  apply gh_pc_imp Z real ad dc th
  · have h := edge co.2.1 (lift nu)
    exact h
  apply gh_pc_all Z real ad dc th co
  have h := gh_pc_imp Z real ad dc th (edge co.2.1 (lift co.2.1)) (edge co.2.1 (lift (lift nu)))
  exact h

include real ad dc th in
theorem gh_union_ord_pc (edge : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P))
    {u} (nu : GhRealName (M:=M) w u) :
    GhPointclass Z w R θ (fun x => GhUnionOrd (M:=M) R P (u x)) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  unfold GhUnionOrd
  apply gh_pc_and Z real ad dc th (gh_union_trans_pc Z real ad dc th @edge nu)
  apply gh_pc_all Z real ad dc th co
  have h := gh_pc_imp Z real ad dc th (edge co.2.1 (gh_real_comp Z real nu co.1))
    (gh_union_trans_pc Z real ad dc th @edge co.2.1)
  exact h

theorem gh_union_trans_iff (wc : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (ax : Rd_entry_d a x F) : GhUnionTrans (M:=M) R P a ↔ M.TransitiveSet x := by
  constructor
  · intro tr y yx z zy
    obtain ⟨b,br,ba,by'⟩ := ((wc.graph_l.2 _ _ ax).2.2 y).mp yx
    obtain ⟨c,cr,cb,cz⟩ := ((wc.graph_l.2 _ _ by').2.2 z).mp zy
    exact (edge _ _ _ _ cz ax).mp (tr b br ba c cr cb)
  intro tr b br ba c cr cb
  obtain ⟨y,_,by'⟩ := wc.function.2.1 _ br
  obtain ⟨z,_,cz⟩ := wc.function.2.1 _ cr
  exact (edge _ _ _ _ cz ax).mpr
    (tr _ ((edge _ _ _ _ by' ax).mp ba) _ ((edge _ _ _ _ cz by').mp cb))

include Z in
set_option maxHeartbeats 1750000 in
theorem gh_union_ord_iff (wc : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (ax : Rd_entry_d a x F) : GhUnionOrd (M:=M) R P a ↔ M.IsOrdinal x := by
  constructor
  · rintro ⟨tr,all⟩
    have tx := (gh_union_trans_iff wc edge ax).mp tr
    have inner y (yx : M.mem y x) : M.TransitiveSet y := by
      obtain ⟨b,br,ba,by'⟩ := ((wc.graph_l.2 _ _ ax).2.2 y).mp yx
      exact (gh_union_trans_iff wc edge by').mp (all _ br ba)
    apply KP.ordinal_of_transitive_l K tx
    intro y yx
    apply Classical.byContradiction
    intro no
    obtainₛ B,bad := ⟪u ∈ x | ¬ Formula.satisfies_isOrdinal_iff(u)⟫
    obtain ⟨u,ub,min⟩ := KP.mem_minimal_exists_d K ⟨y,(bad y).mpr ⟨yx,no⟩⟩
    obtain ⟨ux,nu⟩ := (bad u).mp ub
    apply nu
    apply KP.ordinal_of_transitive_l K (inner u ux)
    intro v vu
    exact Classical.byContradiction fun nv => min v ((bad v).mpr ⟨tx _ ux _ vu,nv⟩) vu
  intro ox
  refine ⟨(gh_union_trans_iff wc edge ax).mpr ox.transitive,?_⟩
  intro b br ba
  obtain ⟨y,_,by'⟩ := wc.function.2.1 _ br
  exact (gh_union_trans_iff wc edge by').mpr (ox.mem ((edge _ _ _ _ by' ax).mp ba)).transitive

include real idx ad dc un in
set_option maxHeartbeats 2300000 in
theorem gh_union_ordinal_slice (q : GhSCSQuotient Z w R f g T)
    (law : ∀ x, M.mem x η ↔ M.mem x T ∧ M.IsOrdinal x) : M.mem η U := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  obtain ⟨P,F,_,B,wc,_,s,edge,read,_⟩ := (gh_parameter_carrier_iff Z real idx).mp q
  have p := (gh_martin_two_suslin Z real ad dc th s).1
  have ep : GhBinaryTest Z w R θ (fun a b => Rd_entry_d a b P) :=
    gh_presented_edges_pc Z real ad dc th p read
  have bp : GhBinaryTest Z w R θ (fun _ b => GhUnionOrd (M:=M) R P b) :=
    fun _ n => gh_union_ord_pc Z real ad dc th @ep n
  obtain ⟨V,v,plus⟩ := gh_union_adjoin Z real idx ad dc th (u:=fun _ => η) wc edge
    (fun _ _ _ h => ((law _).mp h).1) (rule:=fun _ b => GhUnionOrd (M:=M) R P b)
    (fun _ b y _ by' => (gh_union_ord_iff Z wc edge by').trans
      ((and_iff_right (wc.function.bound_l by').2).symm.trans (law y).symm)) @ep @bp
  exact (un η).mpr ⟨V,(plus η).mpr (.inr ⟨f,(real.2 f).mpr (fn0_function_l K idx.fst),rfl⟩),v⟩

#print axioms gh_union_trans_pc
#print axioms gh_union_ord_pc
#print axioms gh_union_trans_iff
#print axioms gh_union_ord_iff
#print axioms gh_union_ordinal_slice
end UltimateL.Intro.RankMarker
