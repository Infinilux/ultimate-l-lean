import UltimateL_WoodinIssue30ShellLos
/-!
# Issue 30: the finite observations on one small comparison

There are no model-of-ZF assumptions in the statements of
`Diagram`, `Input`, `Output`, or `Admits`. The first-order formulas
refer to the same original syntax as the unrestricted theorem.
-/
namespace UltimateL.Intro.WeakCollapse.FiniteShell
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker

open Relative
variable (ψ : Rt_form_m 4)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "original" => issue30PositionSchema issue30MarkSchema addr
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr


section
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

-- w,L,S,R,p,x,f,g,ξ,D
set_predicate FromLeft / fromLeft_m (a:10) bound in M using Z, I, Z.1, (ZF.modelsKP Z) :=
  ⟪Issue30TreeBase(a[0] ,a[1] ,a[2] ) ∧ Baire_d(a[0] ,a[3] ) ∧
    a[5] ∈ a[3] ∧ a[6] ∈ a[3] ∧ a[7] ∈ a[3] ∧
    Issue30Psi[σ,original] (a[4] ,a[2] ,a[5] ,a[6] ,a[7] ,a[8] ,a[9] )⟫

-- ω, words, T, b, c, m, n, β, X in W
set_predicate FromGround / fromGround_m (a:9) bound in M using I, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ Fseq_space_d(a[0] ,a[0] ,a[1] ) ∧
    Formula.satisfies_isTransitive_iff(a[8] ) ∧
    a[0] ⊆ a[8] ∧ a[2] ⊆ a[8] ∧ a[7] ⊆ a[8] ⟫

set_predicate Actual / actual_m (a:2) bound in M using I, Z.1 :=
  ⟪Baire_d(a[0] ,a[1] )⟫
set_predicate FunctionGraph / functionGraph_m (a:1) bound in M using I, Z.1 :=
  ⟪Formula.satisfies_isFunction_iff(a[0] )⟫
set_predicate Letter / letter_m (a:2) bound in M using (ZF.modelsKP Z) :=
  ⟪a[0] ∈ a[1] ∧ KP.ord0_sat_l(a[0] )⟫
set_predicate Represents / represents_m (a:3) bound in M using Z.1 :=
  ⟪entry_sat_l(a[0] ,a[1] ,a[2] )⟫

attribute [local simp] ghDigitTrace_m_freeClosed
-- δ,F,jβ,jb,jT,jc,jm,jn,Q
set_predicate Returned / returned_m (a:9) bound in M using Z, Z.1, (ZF.modelsKP Z) :=
  ⟪KP.ord0_sat_l(a[0] ) ∧
    (Formula.satisfies_extensionalEq_iff_eq(a[0] ,a[2] ) ∨ a[0] ∈ a[2] ) ∧
    Issue30Psi[σ,target] (a[3] ,a[4] ,a[5] ,a[6] ,a[7] ,a[0] ,a[1] ) ∧
    a[1] ⊆ a[8] ∧ ghDigitTrace_sat_l(a[1] ,a[8] ,a[5] ,a[6] ,a[7] ) ∧
    ∀ z, Issue30Read[σ,target] (a[3] ,a[4] ,a[5] ,a[6] ,a[7] ,z) ↔ z ∈ a[1] ⟫
end

structure Diagram where
  M : Structure.{0}
  W : Structure.{0}
  K : Structure.{0}
  N : Structure.{0}
  d : FullMap M N
  u : FullMap W N
  v : FullMap K N
  j : W.Domain → K.Domain
  m : Env M 10
  a : Env W 9
  Q : K.Domain
  J : N.Domain

inductive Request where
  | law (s : Sentence)
  | preserves (n : Nat) (φ : Formula 1 n)

def Admits (A : Diagram) (L : List Request) : Prop :=
  (∀ s, .law s ∈ L → ZF s → A.M.SatisfiesSentence s ∧ A.W.SatisfiesSentence s ∧
      A.N.SatisfiesSentence s) ∧
  (∀ s, .law s ∈ L → ZFC s → A.K.SatisfiesSentence s) ∧
  ∀ {n} (φ : Formula 1 n), .preserves n φ ∈ L → Definitional.Formula.FreeClosed φ →
    ∀ ρ, Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l A.j ρ) φ

namespace Diagram
variable (A : Diagram)
def reals : Env A.K 2 := ⟨fun i => [A.j (A.a.bound 0),A.Q].get i,fun _ => A.Q⟩
def graph : Env A.N 1 := ⟨fun _ => A.J,fun _ => A.J⟩
def arg (z : A.W.Domain) : Env A.W 2 := ⟨fun i => [z,A.a.bound 8].get i,fun _ => z⟩
def entry (z : A.W.Domain) : Env A.N 3 :=
  ⟨fun i => [A.u.map z,A.v.map (A.j z),A.J].get i,fun _ => A.J⟩
def result (δ F : A.K.Domain) : Env A.K 9 :=
  ⟨fun i => [δ,F,A.j (A.a.bound 7),A.j (A.a.bound 3),A.j (A.a.bound 2),
    A.j (A.a.bound 4),A.j (A.a.bound 5),A.j (A.a.bound 6),A.Q].get i,fun _ => F⟩
end Diagram

structure Input (A : Diagram) : Prop where
  mext : Extensional A.M
  wext : Extensional A.W
  kext : Extensional A.K
  next : Extensional A.N
  left : Formula.satisfies A.m (fromLeft_m ψ)
  ground : Formula.satisfies A.a fromGround_m
  actual : Formula.satisfies A.reals actual_m
  common : A.d.map (A.m.bound 3) = A.v.map A.Q
  tree : A.u.map (A.a.bound 2) = A.d.map (A.m.bound 2)
  param : ∀ i : Fin 5, A.u.map (A.a.bound ⟨i.val+3,by omega⟩) = A.d.map (A.m.bound ⟨i.val+4,by omega⟩)
  fn : Formula.satisfies A.graph functionGraph_m
  represented : ∀ z, Formula.satisfies (A.arg z) letter_m → Formula.satisfies (A.entry z) represents_m

def Output (A : Diagram) : Prop :=
  ∃ δ F, A.d.map (A.m.bound 8) = A.v.map δ ∧ A.v.map F = A.d.map (A.m.bound 9) ∧
    Formula.satisfies (A.result δ F) (returned_m ψ)


set_option maxHeartbeats 2400000 in
theorem unrestricted (A : Diagram) (Z : A.M.Models ZF) (ZW : A.W.Models ZF)
    (C : A.K.Models ZFC) (ZN : A.N.Models ZF) (el : Elementary A.j)
    (input : Input ψ A) : Output ψ A := by
  let ZK := ZFC.models_zf_l C
  obtain ⟨left,real,xr,fr,gr,psi⟩ := (fromLeft_sat_l ψ Z A.m).mp input.left
  obtain ⟨aw,sp,tr,sw,st,sb⟩ := (fromGround_sat_l ZW A.a).mp input.ground
  have actual : Baire_d (kp_pair_l (ZF.modelsKP ZK)) (A.j (A.a.bound 0)) A.Q :=
    (actual_sat_l ZK A.reals).mp input.actual
  have fn : Structure.IsSetFunction (kp_pair_l (ZF.modelsKP ZN)) A.J :=
    (functionGraph_sat_l ZN A.graph).mp input.fn
  have rep : ∀ z, A.W.mem z (A.a.bound 8) → A.W.IsOrdinal z →
      Entry_d A.N (A.u.map z) (A.v.map (A.j z)) A.J := by
    intro z zx oz
    exact (represents_sat_l ZN (A.entry z)).mp
      (input.represented z ((letter_sat_l ZW (A.arg z)).mpr ⟨zx,oz⟩))
  obtain ⟨δ,F,od,eq,le,same,win⟩ := issue30_small_cross Z ZW C ZN A.d A.u A.v el left
    aw sp real actual input.common xr fr gr input.tree (input.param 4) (input.param 0)
    (input.param 1) (input.param 2) (input.param 3) tr sw st sb fn rep psi
  obtain ⟨sub,ok⟩ := (issue30_psi_identified ZK _ _ win win).2.2 _ _ actual
  refine ⟨δ,F,eq,same,(returned_sat_l ψ ZK (A.result δ F)).mpr
    ⟨od,le,win,sub,ok,?_⟩⟩
  intro z
  exact ⟨fun ⟨_,_,test,hit⟩ => (issue30_psi_identified ZK _ _ test win).2.1 ▸ hit,
    fun hit => ⟨δ,F,win,hit⟩⟩

#print axioms unrestricted
end UltimateL.Intro.WeakCollapse.FiniteShell
