import RouteACofinalCells
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z

/-- Actual Mostowski collapse of the moving H. Distinct objects share a
real cell; its membership-difference response separates them inside H. -/
theorem actual_moving_collapse {H U Cs w T R : M.Domain} (hu : M.MemberSubset H U)
    (pairH : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    (apps : ∀ G, Recurrent w T G → ∀ x r a y, M.mem x H → M.mem r R →
      KPair_d M a x r → Rd_entry_d a y G → M.mem y H)
    (cover : ∀ L : List M.Domain, (∀ y ∈ L, M.mem y U) → ∃ i C, Rd_entry_d i C Cs ∧ ∀ y∈L,M.mem y C)
    (cell : ∀ i C, Rd_entry_d i C Cs → M.TransitiveSet C ∧ Rd_closed_d C)
    (stock : ∀ i C, Rd_entry_d i C Cs → ∀ nc : Nonempty {x // M.mem x C},
      ∃ G, Recurrent w T G ∧ Responds (R := R) nc ghDiffQuery G) :
    ∃ X P, M.TransitiveSet X ∧ Mc_iso_d H X P ∧
      ∀ a b, Rd_entry_d a b P ↔ M.mem a H ∧ Mc_value_d H a b := by
  apply mc_collapse_l (ZF.models_kpi_l Z)
  intro a ah b bh eq
  obtain ⟨i,C,ic,inside⟩ := cover [a,b] (fun y h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h; rcases h with h|h; exact h ▸ hu a ah; exact h ▸ hu b bh)
  let ac := inside a (by simp)
  let bc := inside b (by simp)
  obtainₛ W,wr := ⟪x ∈ H | x ∈ C⟫
  let aw := (wr a).mpr ⟨ah,ac⟩
  let wn : Nonempty {x // M.mem x W} := ⟨⟨a,aw⟩⟩
  let cn : Nonempty {x // M.mem x C} := ⟨⟨a,ac⟩⟩
  have wit := moving_cell_queries Z wn cn wr (cell i C ic).2 pairH apps (Φ := [⟨2,ghDiffQuery⟩])
    (fun q h => by obtain rfl := List.mem_singleton.mp h; exact stock i C ic cn)
  have ext := gh_local_fragment_extensional Z (fun x h => ((wr x).mp h).2) wn cn (cell i C ic).1 wit
  exact ext a aw b ((wr b).mpr ⟨bh,bc⟩) (fun x xw => eq x ((wr x).mp xw).1)

/-- For C named in H, D=pi(C) really is transitive and the restriction
of pi to H ∩ C is a set-coded isomorphism onto D. No KP in D or T. -/
theorem restrict_collapse_cell {H T P C D : M.Domain}
    (tt : M.TransitiveSet T) (iso : Mc_iso_d H T P)
    (tc : M.TransitiveSet C) (pc : Rd_entry_d C D P) :
    M.TransitiveSet D ∧ ∃ W Q, (∀ x,M.mem x W ↔ M.mem x H ∧ M.mem x C) ∧
      Mc_iso_d W D Q ∧ (∀ a b,Rd_entry_d a b Q ↔ M.mem a W ∧ Rd_entry_d a b P) := by
  let dt := (iso.function.bound_l pc).2
  have values {y} (yd : M.mem y D) : ∃ a, Rd_entry_d a y P ∧ M.mem a C := by
    obtain ⟨a,ay⟩ := iso.onto y (tt D dt y yd)
    exact ⟨a,ay,(iso.member _ _ _ _ ay pc).mpr yd⟩
  have td : M.TransitiveSet D := by
    intro y yd z zy
    obtain ⟨a,ay,ac⟩ := values yd
    obtain ⟨b,bz⟩ := iso.onto z (tt y (tt D dt y yd) z zy)
    exact (iso.member b C z D bz pc).mp (tc a ac b ((iso.member b a z y bz ay).mpr zy))
  obtainₛ W,wr := ⟪a ∈ H | a ∈ C⟫
  obtain ⟨Q,rel,rr⟩ := ZF.exists_restriction Z J P W
  have all a (aw : M.mem a W) : ∃ b, M.mem b D ∧ Rd_entry_d a b Q := by
    obtain ⟨b,_,ab⟩ := iso.function.2.1 a ((wr a).mp aw).1
    exact ⟨b,(iso.member a C b D ab pc).mp ((wr a).mp aw).2,(rr a b).mpr ⟨aw,ab⟩⟩
  have ff : M.IsSetFunctionFromTo J Q W D :=
    ⟨⟨rel,fun a x y ax ay => (fn0_function_l K iso.function).1.2 a x y
      ((rr a x).mp ax).2 ((rr a y).mp ay).2⟩,fun a => ⟨fun aw => by
      obtain ⟨b,_,ab⟩ := all a aw; exact ⟨b,ab⟩,fun ⟨b,ab⟩ => ((rr a b).mp ab).1⟩,all⟩
  refine ⟨td,W,Q,wr,⟨⟨fn0_of_function_l K ff,?_,?_⟩,?_⟩,rr⟩
  · intro y yd
    obtain ⟨a,ay,ac⟩ := values yd
    exact ⟨a,(rr a y).mpr ⟨(wr a).mpr ⟨(iso.function.bound_l ay).1,ac⟩,ay⟩⟩
  · intro a b x y ax by'
    exact iso.member a b x y ((rr a x).mp ax).2 ((rr b y).mp by').2
  · intro a b y ay by'
    exact iso.injective a b y ((rr a y).mp ay).2 ((rr b y).mp by').2

/-- Finite formula truth on C versus its actual image D. This is useful
even though H∩C itself need not be transitive. -/
theorem paired_cell_formula {H T P C D w Ops R : M.Domain}
    (tt : M.TransitiveSet T) (iso : Mc_iso_d H T P)
    (tc : M.TransitiveSet C) (rc : Rd_closed_d C) (pc : Rd_entry_d C D P)
    (pairH : ∀ p a b, M.mem a H → M.mem b H → KPair_d M p a b → M.mem p H)
    (apps : ∀ G, Recurrent w Ops G → ∀ x r a y, M.mem x H → M.mem r R →
      KPair_d M a x r → Rd_entry_d a y G → M.mem y H)
    (h0 : M.Domain) (h0c : M.mem h0 C) (h0h : M.mem h0 H)
    {n : Nat} (φ : Formula 1 n) (cl : φ.FreeClosed)
    (stock : ∀ nc : Nonempty {x // M.mem x C}, ∀ q ∈ ghPureQueries φ cl,
      ∃ G, Recurrent w Ops G ∧ Responds (R := R) nc q.2 G)
    (a b : Fin n → M.Domain) (ac : ∀ i, M.mem (a i) C) (map : ∀ i, Rd_entry_d (a i) (b i) P) :
    ∃ (nc : Nonempty {x // M.mem x C}) (nd : Nonempty {x // M.mem x D})
      (ρ : Env (rt_model_l C nc) n) (η : Env (rt_model_l D nd) n),
      (∀ i,(ρ.bound i).val=a i ∧ (η.bound i).val=b i) ∧
       (Formula.satisfies ρ φ ↔ Formula.satisfies η φ) := by
  obtain ⟨_,W,Q,wr,qi,qr⟩ := restrict_collapse_cell Z tt iso tc pc
  let nw : Nonempty {x // M.mem x W} := ⟨⟨h0,(wr h0).mpr ⟨h0h,h0c⟩⟩⟩
  let nc : Nonempty {x // M.mem x C} := ⟨⟨h0,h0c⟩⟩
  let nd := qi.toMc_map_d.nonempty_l nw
  let aw i := (wr (a i)).mpr ⟨(iso.function.bound_l (map i)).1,ac i⟩
  let bd i := (iso.member _ _ _ _ (map i) pc).mp (ac i)
  let e : Env (rt_model_l W nw) n := ⟨fun i => ⟨a i,aw i⟩,fun _ => Classical.choice nw⟩
  let η : Env (rt_model_l D nd) n := ⟨fun i => ⟨b i,bd i⟩,fun _ => Classical.choice nd⟩
  let ρ := image_env_l (ghHullInc (fun x h => ((wr x).mp h).2) nw nc) e
  have yes := moving_cell_agreement Z nw nc wr φ cl rc pairH apps (stock nc) e
  have lifted := qi.toMc_map_d.formula_l nw nd φ cl e η (fun i => (qr (a i) (b i)).mpr ⟨aw i,map i⟩)
  exact ⟨nc,nd,ρ,η,fun _ => ⟨rfl,rfl⟩,yes.symm.trans lifted⟩
#print axioms actual_moving_collapse
#print axioms restrict_collapse_cell
#print axioms paired_cell_formula
end UltimateL.RouteA
