import UltimateL_WoodinGHPresentedAdjunctionExact

/-! The whole unordered-pair step of rudimentary closure, rather than a
single pair or an uninstantiated predicate.  No presentation of the
membership predicates for the new sets is an input. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R θ f g P T F : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ) (idx : Kc_index_d J w f g)
    {rel : M.Domain → M.Domain → Prop}
    (wf : Wc_map_d R P T F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (rel a b ↔ M.mem x y))

def GhAdjEq (R : M.Domain) (edge : M.Domain → M.Domain → Prop) (p q : M.Domain) : Prop :=
  ∀ c, M.mem c R → (edge c p ↔ edge c q)

def GhAdjParamPair (w R f g : M.Domain) (edge : M.Domain → M.Domain → Prop) (k b : M.Domain) : Prop :=
  ∃ p, M.mem p R ∧ ∃ q, M.mem q R ∧ GhCodePair w f g p q k ∧
    (GhAdjEq (M := M) R edge b p ∨ GhAdjEq (M := M) R edge b q)

include Z wf edge in
theorem gh_adj_eq_value {p q x y : M.Domain} (px : Rd_entry_d p x F) (qy : Rd_entry_d q y F) :
    GhAdjEq (M := M) R rel p q ↔ x = y := by
  constructor
  · intro same
    apply Z.1.eq_of_same_members
    intro v
    constructor
    · intro vx
      obtain ⟨c,cr,cv⟩ := wf.onto v (wf.transitive x (wf.function.bound_l px).2 v vx)
      exact (edge c q v y cv qy).mp ((same c cr).mp ((edge c p v x cv px).mpr vx))
    · intro vy
      obtain ⟨c,cr,cv⟩ := wf.onto v (wf.transitive y (wf.function.bound_l qy).2 v vy)
      exact (edge c p v x cv px).mp ((same c cr).mpr ((edge c q v y cv qy).mpr vy))
  · rintro rfl c cr
    obtain ⟨v,_,cv⟩ := wf.function.2.1 c cr
    exact (edge c p v x cv px).trans (edge c q v x cv qy).symm

include real ad dc th in
theorem gh_adj_eq_pointclass (er : GhBinaryTest Z w R θ rel) :
    GhBinaryTest Z w R θ (GhAdjEq (M := M) R rel) := by
  intro A B na nb
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  exact gh_pc_all Z real ad dc th co (body := fun x c => rel c (A x) ↔ rel c (B x))
    (gh_pc_iff Z real ad dc th (er co.2.1 (gh_real_comp Z real na co.1))
      (er co.2.1 (gh_real_comp Z real nb co.1)))

include real ad dc th in
theorem gh_adj_pair_membership_pointclass (er : GhBinaryTest Z w R θ rel) (f g : M.Domain) :
    GhBinaryTest Z w R θ (GhAdjParamPair (M := M) w R f g rel) := by
  obtain ⟨l,r,co⟩ := gh_coordinates Z real
  have top := gh_pc_unconditional_top Z real ad dc th
  have e : GhBinaryTest Z w R θ (GhAdjEq (M := M) R rel) := @gh_adj_eq_pointclass _ Z w R θ real ad dc th rel @er
  intro A B na nb
  let pp x p q := GhCodePair w f g p q (A x) ∧
    (GhAdjEq (M := M) R rel (B x) p ∨ GhAdjEq (M := M) R rel (B x) q)
  refine gh_pc_ex Z real ad dc th co (body := fun x p => ∃ q, M.mem q R ∧ pp x p q) ?_
  refine gh_pc_ex Z real ad dc th co (body := fun x q => pp (l x) (r x) q) ?_
  have aa := gh_real_comp Z real co.2.1 co.1
  have ll := gh_real_comp Z real co.1 co.1
  exact gh_pc_and Z real ad dc th (gh_pc_name_pair Z real ad dc th top aa co.2.1 (gh_real_comp Z real na ll) f g)
    (gh_pc_or Z real ad dc th (e (gh_real_comp Z real nb ll) aa) (e (gh_real_comp Z real nb ll) co.2.1))

include real ad dc th idx wf edge in
set_option maxHeartbeats 1800000 in
theorem gh_presented_unordered_pair_layer (er : GhBinaryTest Z w R θ rel) :
    ∃ (u : M.Domain → M.Domain) (X : M.Domain), GhPresented Z w R θ X ∧
      (∀ p q k x y, M.mem p R → M.mem q R → GhCodePair w f g p q k →
        Rd_entry_d p x F → Rd_entry_d q y F → ∀ v, M.mem v (u k) ↔ v=x ∨ v=y) ∧
      (∀ x y, M.mem x T → M.mem y T → ∃ k, M.mem k R ∧ ∀ v, M.mem v (u k) ↔ v=x ∨ v=y) ∧
      ∀ (i j : Bool) p q a b c z y, M.mem p R → M.mem q R →
        GhCodePair w f g p (ghAnchorTag (M := M) f g i) a →
        GhCodePair w f g q (ghAnchorTag (M := M) f g j) b → GhCodePair w f g a b c →
        GhAdjValue (M := M) F u i p z → GhAdjValue (M := M) F u j q y → (M.mem c X ↔ M.mem z y) := by
  classical
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have make (k : M.Domain) (kr : M.mem k R) : ∃ t, ∀ p q x y, M.mem p R → M.mem q R →
      GhCodePair w f g p q k → Rd_entry_d p x F → Rd_entry_d q y F → ∀ v, M.mem v t ↔ v=x ∨ v=y := by
    obtain ⟨p,q,pf,qf,code⟩ := gh_adj_unpair_real Z idx (rf k kr)
    have pr := (real.2 p).mpr (fn0_function_l K pf)
    have qr := (real.2 q).mpr (fn0_function_l K qf)
    obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
    obtain ⟨y,_,qy⟩ := wf.function.2.1 q qr
    obtain ⟨t,h⟩ := KP.exists_pair K x y
    refine ⟨t,?_⟩
    intro p' q' x' y' pr' qr' code' pv' qv' v
    obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx pf qf (rf p' pr') (rf q' qr') code code'
    obtain rfl := (fn0_function_l K wf.function).1.2 _ _ _ px pv'
    obtain rfl := (fn0_function_l K wf.function).1.2 _ _ _ qy qv'
    exact h v
  let u (k : M.Domain) := if hk : M.mem k R then (make k hk).choose else T
  have law p q k x y (pr : M.mem p R) (qr : M.mem q R) (cc : GhCodePair w f g p q k)
      (px : Rd_entry_d p x F) (qy : Rd_entry_d q y F) v : M.mem v (u k) ↔ v=x ∨ v=y := by
    have kr := (real.2 k).mpr (fn0_function_l K cc.1)
    simpa [u,kr] using (make k kr).choose_spec p q x y pr qr cc px qy v
  have sub k (kr : M.mem k R) : M.MemberSubset (u k) T := by
    obtain ⟨p,q,pf,qf,cc⟩ := gh_adj_unpair_real Z idx (rf k kr)
    have pr := (real.2 p).mpr (fn0_function_l K pf)
    have qr := (real.2 q).mpr (fn0_function_l K qf)
    obtain ⟨x,xt,px⟩ := wf.function.2.1 p pr
    obtain ⟨y,yt,qy⟩ := wf.function.2.1 q qr
    intro v vt
    rcases (law p q k x y pr qr cc px qy v).mp vt with rfl|rfl <;> assumption
  let rule := GhAdjParamPair (M := M) w R f g rel
  have read k b y (kr : M.mem k R) (by' : Rd_entry_d b y F) : rule k b ↔ M.mem y (u k) := by
    constructor
    · rintro ⟨p,pr,q,qr,cc,he⟩
      obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
      obtain ⟨z,_,qz⟩ := wf.function.2.1 q qr
      exact (law p q k x z pr qr cc px qz y).mpr
        (he.imp (gh_adj_eq_value Z wf edge by' px).mp (gh_adj_eq_value Z wf edge by' qz).mp)
    · intro yk
      obtain ⟨p,q,pf,qf,cc⟩ := gh_adj_unpair_real Z idx (rf k kr)
      have pr := (real.2 p).mpr (fn0_function_l K pf)
      have qr := (real.2 q).mpr (fn0_function_l K qf)
      obtain ⟨x,_,px⟩ := wf.function.2.1 p pr
      obtain ⟨z,_,qz⟩ := wf.function.2.1 q qr
      exact ⟨p,pr,q,qr,cc,((law p q k x z pr qr cc px qz y).mp yk).imp
        (gh_adj_eq_value Z wf edge by' px).mpr (gh_adj_eq_value Z wf edge by' qz).mpr⟩
  obtain ⟨X,xp,rd⟩ := gh_adjoin_subset_family_exact Z real ad dc th idx wf edge sub read @er
    (@gh_adj_pair_membership_pointclass _ Z w R θ real ad dc th rel @er f g)
  refine ⟨u,X,xp,law,?_,rd⟩
  intro x y xt yt
  obtain ⟨p,pr,px⟩ := wf.onto x xt
  obtain ⟨q,qr,qy⟩ := wf.onto y yt
  obtain ⟨k,cc⟩ := gh_codePair_exists Z real.1 idx (rf p pr) (rf q qr)
  exact ⟨k,(real.2 k).mpr (fn0_function_l K cc.1),law p q k x y pr qr cc px qy⟩

#print axioms gh_presented_unordered_pair_layer
end UltimateL.Intro.RankMarker
