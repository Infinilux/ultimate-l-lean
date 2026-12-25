import UltimateL_WoodinIssue30LadderRead
/-!
# Evaluating a genuine tower representative in the small factor

At each accepting condition the restriction of its own actual seed
is the seed at the representative's domain. The proof uses neither
an external well-founded collapse nor absoluteness of full towers.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} {C : M.Models ZFC} {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

open Ultra SmallStep
variable {N K : Structure.{0}} {e : FullMap M N} {j : M.Domain → K.Domain}
  {H G : N.Domain} {δ Q T γ P A R α : M.Domain}

variable (C) (c : K.Models ZFC) (el : Elementary j)
local_alias "Z'" => ZFC.models_zf_l c
local_alias "I'" => kp_pair_l (ZF.modelsKP Z')
variable {D f p t : M.Domain} {n : Nat} {φ : UnarySchema n} {a : Env M n}

include C c el in
theorem image_accept :
    Issue30Accept C X f p t ↔ Issue30Accept c (j X) (j f) (j p) (j t) := by
  let ρ : Env M 4 := ⟨fun i => [X,f,p,t].get i,fun _ => X⟩
  apply (issue30Accept_sat_l C ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
  apply (el _ (issue30Accept_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ).trans
  exact issue30Accept_sat_l c (image_env_l j ρ) _ _ _ _

include C c el in
theorem image_function :
    M.IsSetFunctionFromTo I f D A ↔ K.IsSetFunctionFromTo I' (j f) (j D) (j A) := by
  let ρ : Env M 3 := ⟨fun i => [f,D,A].get i,fun _ => f⟩
  apply (Formula.satisfies_isFunctionFromTo_iff I Z.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
  apply (el _ (Formula.isFunctionFromTo_freeClosed _ _ _ _ rfl rfl rfl) ρ).trans
  exact Formula.satisfies_isFunctionFromTo_iff I' Z'.1 (image_env_l j ρ) _ _ _

include C c el in
theorem image_exact :
    Issue30Exact φ a w A ↔ Issue30Exact φ (image_env_l j a) (j w) (j A) := by
  apply (issue30Exact_sat_l Z φ a w A).symm.trans
  apply (el _ (issue30Exact_closed φ) _).trans
  rw [image_env_push_l,image_env_push_l]
  exact issue30Exact_sat_l Z' φ _ _ _

include C el in
theorem seed_restrict (un : M.IsUnionOf X D) (up : M.IsUnionOf Y p)
    (le : Ft_le_d (M:=M) p D) {u v : K.Domain}
    (little : ∀ z, K.mem z u ↔ ∃ a, M.mem a X ∧ j a = z)
    (big : ∀ z, K.mem z v ↔ ∃ a, M.mem a Y ∧ j a = z) :
    Sp_inter_d (j X) v u := by
  have sub := (ft_le_read_l Z.1 up un le).1
  intro z
  constructor
  · intro hz
    obtain ⟨a,ax,rfl⟩ := (little z).mp hz
    exact ⟨(big _).mpr ⟨a,sub _ ax,rfl⟩,(issue30_elem_mem el _ _).mp ax⟩
  · rintro ⟨hz,hx⟩
    obtain ⟨a,_,rfl⟩ := (big z).mp hz
    exact (little _).mpr ⟨a,(issue30_elem_mem el _ _).mpr hx,rfl⟩

include C c el in
theorem seed_value {g : M.Domain → Prop} (seed : ∀ p, g p → HasSeed j p)
    (un : M.IsUnionOf X D) (fn : M.IsSetFunctionFromTo I f D A)
    (gd : g D) (ex : Issue30Exact φ a w A) :
    ∃ z, Fn0_d (M:=K) (j w) (j w) z ∧ φ.denote (image_env_l j a) z ∧
      ∀ p t, g p → Ft_le_d (M:=M) p D → Issue30Accept C X f p t → K.mem (j t) z := by
  obtain ⟨B,u,ub,ud,little⟩ := seed D gd
  obtain rfl := un.eq Z.1 ub
  have graph := (image_function C c el).mp fn
  obtain ⟨z,za,uz⟩ := graph.2.2 _ ud
  obtain ⟨rz,yes⟩ := ((image_exact C c el).mp ex z).mp za
  refine ⟨z,rz,yes,?_⟩
  intro p t gp le acc
  obtain ⟨Y,v,up,vp,big⟩ := seed p gp
  obtain ⟨y,⟨r,cap,edge⟩,ty⟩ := (image_accept C c el).mp acc v vp
  have eq := (seed_restrict C el un up le little big).unique_l Z'.1 cap
  subst r
  exact graph.1.2 u y z edge uz ▸ ty

#print axioms image_accept
#print axioms image_function
#print axioms image_exact
#print axioms seed_restrict
#print axioms seed_value
end UltimateL.Intro.WeakCollapse.Steel66
