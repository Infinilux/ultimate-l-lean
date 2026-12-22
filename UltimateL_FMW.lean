import UltimateL_FilterCoverage

/-!
# Feng–Magidor–Woodin characterization, Poveda Theorem 3.2

The forward direction uses one filter space per forcing. All names of
reals are handled simultaneously by an ordinal alphabet. A branch in
the ground model yields an actual residual point of that space. In a
generic extension, any real supplies a table component and the lifted
generic makes a branch through one of the two original trees. Disjointness
for new reals is also available by the synchronous-product rank theorem.
The converse was proved in ResidualBranch by forcing with nonempty opens.
-/
namespace UltimateL.Sealing.FMW
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro
universe u v
variable {M : Structure.{u}} {w R A H L N X τ f : M.Domain}


variable {Y F T S P U : M.Domain} (Z : M.Models ZF) (C : M.Models ZFC)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (count : ∃ enum : Nat → M.Domain, Function.Surjective enum)
include C count

/-- A single actual generic and projection reflection bring coverage
of old reals back to the ground. This step requires an inhabited poset. -/
theorem old_cover (ord : Cond_order_d M P U P) (ne : ∃ p, M.mem p P)
    (hw : M.IsOmega w) (alpha : M.IsCartesianProduct I Y w H) (words : Fseq_space_d I w Y F)
    (t : Tree_d (M := M) F T) (s : Tree_d (M := M) F S)
    (forced : Cr_force_cover_d (M := M) P U w Y F T S)
    {r} (fr : Fn0_d (M := M) w w r) :
    Tp_projection_d I w w Y F T r ∨ Tp_projection_d I w w Y F S r := by
  obtain ⟨l,onto⟩ := count
  obtain ⟨p,hp⟩ := ne
  obtain ⟨G,g,gp⟩ := internal_generic_l ord l onto hp
    (fun h => KP.mem_irrefl_d (ZF.modelsKP Z) P (h ▸ hp))
  obtain ⟨j,ck,full,inj⟩ := check_map_l ord Z g gp
  have ev x := (gval_check_map_l ord Z g gp j ck x (j x)).mpr rfl
  have W := preserves_zf_l ord Z g
  have ew := image_omega_kp_l j inj full Z (ZF.modelsKP W) hw
  have ff := fn0_function_l (ZF.modelsKP Z) fr
  have lifted := image_function_l (hEN := W.1) (hPN := KP.exists_pair (ZF.modelsKP W)) j inj full ff
  have cover := Cr_force_cover_d.truth_l C forced ord g j ev (j r)
    (fn0_of_function_l (ZF.modelsKP W) lifted)
  have lower {B} (tree : Tree_d (M := M) F B) := tp_projection_reflect_l Z W j inj full
    hw ew (ZFC.dc_l I C hw) alpha words tree ff
  exact cover.imp (lower t) (lower s)

/-- The same trees work for the two ground sections and the forced cover. -/
theorem complementing (ord : Cond_order_d M P U P) (ne : ∃ p, M.mem p P)
    (real : Baire_d I w R) (top : UniversalBaire (M := M) w R A) :
    ∃ H Y F T S, M.IsOrdinal H ∧ M.IsCartesianProduct I Y w H ∧ Fseq_space_d I w Y F ∧
      Tree_d (M := M) F T ∧ Tree_d (M := M) F S ∧
      (∀ x, Fn0_d w w x → (Tp_projection_d I w w Y F T x ↔ M.mem x A) ∧
        (Tp_projection_d I w w Y F S x ↔ ¬ M.mem x A)) ∧
      Cr_force_cover_d (M := M) P U w Y F T S := by
  obtain ⟨K,W,Q,H',J,L',N',slots,c⟩ := codes_exists Z C P U w
  obtain ⟨X',τ',f',s⟩ := space_exists Z real H' L' N'
  obtain ⟨B,dense,D,hD,prop⟩ := top X' τ' f' (s.topology Z) (s.continuous Z)
  obtainₛ D',comp := ⟪x ∈ X' | x ∉ D⟫
  obtain ⟨Y',alpha⟩ := ZF.exists_cartesianProduct Z I w H'
  obtain ⟨F',words⟩ := ZF.fseq_space_exists_l I Z real.1 Y'
  obtain ⟨G,m₀⟩ := marked_exists Z w H' L' N' X' B D Y'
  obtain ⟨G',m₁⟩ := marked_exists Z w H' L' N' X' B D' Y'
  obtain ⟨T',t₀⟩ := word_tree Z L' G F'
  obtain ⟨S',t₁⟩ := word_tree Z L' G' F'
  have forced := forced_cover Z C ord real.1 slots c s alpha dense hD comp m₀ m₁ t₀ t₁ count
  refine ⟨H',Y',F',T',S',c.ord,alpha,words,t₀.tree,t₁.tree,?_,forced⟩
  intro r fr
  have covers := old_cover Z C count ord ne real.1 alpha words t₀.tree t₁.tree forced fr
  have pos (pr : Tp_projection_d I w w Y' F' T' r) : M.mem r A := by
    obtain ⟨x,hx,xd,res,xr⟩ := ground_projection Z real (c.order ord) s words m₀ t₀ pr
    obtain ⟨y,_,xy,ya⟩ := (prop x hx res).mp xd
    have eq := (fn0_function_l (ZF.modelsKP Z) s.map).1.2 _ _ _ xy xr
    exact eq ▸ ya
  have neg (pr : Tp_projection_d I w w Y' F' S' r) : ¬ M.mem r A := by
    obtain ⟨x,hx,xd,res,xr⟩ := ground_projection Z real (c.order ord) s words m₁ t₁ pr
    exact fun ra => ((comp x).mp xd).2 ((prop x hx res).mpr ⟨r,
      (real.2 r).mpr (fn0_function_l (ZF.modelsKP Z) fr),xr,ra⟩)
  exact ⟨⟨pos,fun ra => covers.resolve_right (fun pr => neg pr ra)⟩,
    ⟨neg,fun ra => covers.resolve_left (fun pr => ra (pos pr))⟩⟩

/-- If P is empty, use ground sections from a singleton forcing;
the universally quantified forcing clause for P is then vacuous. -/
theorem top_tree_countable (real : Baire_d I w R) (top : UniversalBaire (M := M) w R A) :
    TreeUB Z w A := by
  intro P' U' ord
  by_cases ne : ∃ p, M.mem p P'
  · exact complementing Z C count ord ne real top
  obtain ⟨B,hB⟩ := KP.exists_pair (ZF.modelsKP Z) P' P'
  obtainₛ E,_rel,hE := ⟪p,q ∈ B | p = q⟫ using (I)
  have one : Cond_order_d M B E B := by
    constructor
    · exact fun p hp => (hE _ _).mpr ⟨hp,hp,rfl⟩
    · intro p q r hp _ hr pq qr
      exact (hE _ _).mpr ⟨hp,hr,((hE _ _).mp pq).2.2.trans ((hE _ _).mp qr).2.2⟩
    · exact fun p _ rel => (KP.mem_irrefl_d (ZF.modelsKP Z) B ((hE p B).mp rel).2.1).elim
  obtain ⟨H',Y',F',T',S',oh,alpha,space,t,s,pair,_⟩ :=
    complementing Z C count one ⟨P',(hB P').mpr (.inl rfl)⟩ real top
  exact ⟨H',Y',F',T',S',oh,alpha,space,t,s,pair,fun p hp => (ne ⟨p,hp⟩).elim⟩

set_predicate TopTrees / topTrees_m (a:3) bound in M using Z, Z.1, I
    satisfies topTrees_sat_l :=
  ⟪baire_sat_l(a[0] ,a[1]) → UniversalBaire(a[0] ,a[1] ,a[2]) → treeUB_sat_l(a[0] ,a[2])⟫

omit count in
/-- The topology-to-tree implication applies in every model of ZFC. -/
theorem top_tree (real : Baire_d I w R) (top : UniversalBaire (M := M) w R A) :
    TreeUB Z w A := by
  let ρ : Env M 3 := ⟨fun i => [w,R,A].get i,fun _ => w⟩
  obtain ⟨N',_,theories,η,tr,cnt⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have CN := (theories ZFC).mpr C
  have ZN := ZFC.models_zf_l CN
  have reflects := (topTrees_sat_l Z ρ).symm.trans
    ((tr topTrees_m topTrees_m_freeClosed).trans (topTrees_sat_l ZN η))
  exact reflects.mpr (fun hr ht => top_tree_countable ZN CN cnt hr ht) real top

end UltimateL.Sealing.FMW

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open UltimateL.Intro
universe u
variable {M : Structure.{u}}

/-- Theorem 3.2, in the exact form used for the topological Π₂ formula. -/
theorem theorem32 (C : M.Models ZFC) : UltimateL.Intro.FMW (ZFC.models_zf_l C) :=
  fun {_ _ _} real _ => ⟨FMW.top_tree _ C real,tree_top _ C real⟩

end UltimateL.Sealing
