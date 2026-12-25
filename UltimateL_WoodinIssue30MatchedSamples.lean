import UltimateL_WoodinIssue30ProductOldRead
/-!
# Taking the actual matched generics on every finite list

No factor or generic is a premise of samples_exist. The first-order
record forgets auxiliary data only after obtaining the one common
filter with both directions of the bounded-table characterization.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

structure Sample (C : M.Models ZFC) (w Λ pack : M.Domain) (Φ : List Lr_formula) where
  W : Structure.{0}
  K : Structure.{0}
  kw : W.Models KP
  kk : K.Models KP
  u : FullMap W M
  v : FullMap K M
  π : W.Domain → M.Domain
  σ : K.Domain → M.Domain
  j : W.Domain → K.Domain
  ground : Correct Φ π
  factor : Correct Φ σ
  triangle : ∀ z, σ (j z) = π z
  n : W.Domain
  l : W.Domain
  x : W.Domain
  omega : π n = w
  height : π l = Λ
  packed : π x = pack
  X : M.Domain
  range : HasRange u X
  J : M.Domain
  fn : M.IsSetFunction I J
  graph : ∀ a, Entry_d M (u.map a) (v.map (j a)) J
  A : W.Domain
  P : W.Domain
  R : W.Domain
  H : M.Domain
  poset : Standard kw n l A P R
  sub : M.MemberSubset H (u.map P)
  generic : Generic_d W P R P (fun p => M.mem (u.map p) H)
  Q : K.Domain
  actual : Formula.satisfies (⟨fun i => [j n,Q].get i,fun _ => Q⟩ : Env K 2) actual_m
  agreed : ∀ z, M.mem z (v.map Q) ↔ Fn0_d (M:=M) (u.map n) (u.map n) z ∧
    OldRead u kw (fun p => M.mem (u.map p) H) n l z

namespace SmallFactor
variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ}
  {R : List Request} {ψ : Rt_form_m 4} (s : SmallFactor D Λ V b R ψ)

theorem tables {H z : M.Domain} :
    s.BoundedRead H z ↔
    OldRead D.groundMap s.native (fun p => M.mem p.val H) D.wLeft s.stages.l z := by
  constructor
  · rintro ⟨a,A,P,S,U,al,std,cut,D₀,sq,read⟩
    have eq : (fun p : D.left.Domain => M.mem p.val U) =
        (fun p => D.left.mem p P ∧ M.mem p.val H) := funext fun p => propext (cut _)
    exact ⟨a,A,P,S,D₀,al,std,sq,eq ▸ read⟩
  · rintro ⟨a,A,P,S,D₀,al,std,sq,read⟩
    obtainₛ U,cut := ⟪x ∈ P.val | x ∈ H⟫
    have eq : (fun p : D.left.Domain => M.mem p.val U) =
        (fun p => D.left.mem p P ∧ M.mem p.val H) := funext fun p => propext (cut _)
    exact ⟨a,A,P,S,U,al,std,cut,D₀,sq,eq.symm ▸ read⟩
end SmallFactor

theorem samples_exist (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
    (rank : V_d I Λ V) (cond : Ct_cond_d I w V b)
    (cof : Unbounded C Λ) (ψ : Rt_form_m 4) (pack : M.Domain) (Φ : List Lr_formula) :
    Nonempty (Sample C w Λ pack Φ) := by
  obtain ⟨R,build⟩ := actual_full_match C hw lim wl rank cond cof ψ
  obtain ⟨θ,H,χ,L,B,X,Y,_,px,_,_,_,_,D,s,Q,_,act,A,P,S,G,matchG,_⟩ := build pack Φ
  have tests : ∀ q ∈ Φ, q ∈ reflectList R
      (towerQuestions ++ (realQuestions ++ (tableQ :: (ordinaryQuestions ++ Φ)))) :=
    fun q h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append.mpr (.inr (List.mem_append.mpr (.inr
        (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))))))))))
  obtain ⟨x,eq⟩ := (s.ground.range _).mp px
  have omega := D.ground.unique_l (s.gp D.wLeft) (D.ground.omega_l Z hw)
  have keep : s.j D.wLeft = D.wRight := by
    apply Subtype.ext
    apply D.tower.inj_l (s.gs _)
    rw [s.triangle,omega]
    exact D.tower.omega_l Z hw
  have kk := (KPi.models_iff_l.mp D.tower.native).1
  refine ⟨⟨D.left,D.right,s.native,kk,D.groundMap,D.towerMap,s.π,s.σ,s.j,
    (fun q h => s.ground.sat _ (tests q h)),(fun q h => s.factor.sat _ (tests q h)),
    s.triangle,D.wLeft,s.stages.l,x,omega,s.stages.parameters.2.1,eq,D.W,?_,D.J,
    D.graph.1,s.gj,A,P,S,G,matchG.whole,matchG.proper,matchG.generic,Q,?_,?_⟩⟩
  · exact fun y => ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,eq⟩ => eq ▸ x.property⟩
  · rw [keep]
    exact act
  · exact fun z => (matchG.exact z).trans (and_congr_right fun _ => s.tables)

#print axioms samples_exist
end UltimateL.Intro.WeakCollapse.Steel66
