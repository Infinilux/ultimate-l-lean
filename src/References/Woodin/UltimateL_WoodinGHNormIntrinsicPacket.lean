import UltimateL_WoodinGHNormHardPackedPass
import UltimateL_WoodinGHTemplateDerivation

/-! A fixed first-order certificate class.  No diagram or minimum graph is a
free parameter.  The read graph, the candidate Jensen certificate, and the
genuinely passing row are bound by the displayed formulas. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

noncomputable def ghNormGoal_m {n} (E R x f g : Term n) : Formula 1 n :=
  rt_lower_m (ghTraceReal decode decode_closed) E R (fun i => [x,f,g].get i)

theorem ghNormGoal_m_freeClosed {n} (E R x f g : Term n)
    (e : E.freeSupport = []) (s : R.freeSupport = []) (h : x.freeSupport = [])
    (p : f.freeSupport = []) (q : g.freeSupport = []) : (ghNormGoal_m E R x f g).FreeClosed :=
  rt_lower_closed_l _ E R _ e s (Fin.cases h (Fin.cases p (Fin.cases q (fun i => i.elim0))))

attribute [local simp] ghNormGoal_m_freeClosed ghRTFour_m_freeClosed

theorem ghNormGoal_sat_l (ext : Extensional M) {n} (ρ : Env M n) (E R x f g : Term n) :
    Formula.satisfies ρ (ghNormGoal_m E R x f g) ↔
      GhFixedGoal (M:=M) (x.eval ρ) (f.eval ρ) (g.eval ρ) (E.eval ρ) (R.eval ρ) := by
  have eq : (fun i : Fin 3 => ([x,f,g].get i).eval ρ) =
      fun i => [x.eval ρ,f.eval ρ,g.eval ρ].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))
  exact (rt_lower_sat_l ext _ ρ E R (fun i => [x,f,g].get i)).trans
    (Iff.of_eq (congrArg (Rt_truth_d (E.eval ρ) (R.eval ρ) _) eq))

variable (eval : Rt_form_m 4)

set_predicate GhNormAdmittedPass / ghNormAdmittedPass_m (w R I x f g H) in M using Z, J, Z.1, eval :=
  ⟪∃ r ∈ R, ∃ E, E ⊆ R ∧
    (∀ z ∈ R, z ∈ E ↔ ∃ c ∈ R, GhCodePair(w,f,g,r,z,c) ∧ ghRTFour_sat_l(H,R,c,x,f,g)) ∧
    ghNormGoal_sat_l(E,R,x,f,g) ∧
    ∀ Y, Y ⊆ R → ghNormGoal_sat_l(Y,R,x,f,g) → GhRed_d(R,I,E,Y)⟫

theorem gh_norm_admitted_pass_iff (w R I x f g H : M.Domain) :
    GhNormAdmittedPass Z eval w R I x f g H ↔ GhNormCertPassingRow Z w R I x f g eval H := by
  have e c : GhRTFour eval H R c x f g ↔ GhNormCertValue R x f g eval H c := by
    exact Iff.of_eq (congrArg (Rt_truth_d H R eval)
      (funext (Fin.cases rfl (fun _ => rfl))))
  constructor
  · rintro ⟨r,rr,Y,yr,read,yes,least⟩
    exact ⟨r,Y,rr,yr,fun z zr => (read z zr).trans (exists_congr fun c =>
      and_congr_right fun _ => and_congr_right fun _ => e c),yes,least⟩
  · rintro ⟨r,Y,rr,yr,read,yes,least⟩
    exact ⟨r,rr,Y,yr,fun z zr => (read z zr).trans (exists_congr fun c =>
      and_congr_right fun _ => and_congr_right fun _ => (e c).symm),yes,least⟩

set_predicate GhNormChartBase / ghNormChartBase_m (w R f g T L G) in M using Z, J, Z.1 :=
  ⟪L ⊆ R ∧ Formula.satisfies_isTransitive_iff(T) ∧
    ∃ Q, wc_map_sat_l(R,Q,T,G) ∧
    (∀ a b, rd_entry0_sat_l(a,b,Q) ↔ a ∈ R ∧ b ∈ R ∧ ∃ c, GhCodePair(w,f,g,a,b,c) ∧ c ∈ L) ∧
    (∀ a b i j, rd_entry0_sat_l(a,i,G) → rd_entry0_sat_l(b,j,G) →
      (rd_entry0_sat_l(a,b,Q) ↔ i ∈ j)) ∧
    (∀ a ∈ R, ∀ v, GhCodePair(w,f,g,a,f,v) → rd_entry0_sat_l(v,a,G))⟫

set_predicate GhNormChartTags / ghNormChartTags_m (w R f g H L G D t) in M using Z, Z.1 :=
  ⟪∃ a ∈ R, ∃ b ∈ R, ∃ m ∈ R, GhCodePair(w,f,g,a,b,m) ∧ rd_entry0_sat_l(a,t,G) ∧ rd_entry0_sat_l(b,D,G) ∧
    (∀ u ∈ R, u ∈ L ↔ ∃ c ∈ H, GhCodePair(w,f,g,u,f,c)) ∧
    (∀ u ∈ R, u = m ↔ ∃ c ∈ H, GhCodePair(w,f,g,u,g,c))⟫

set_predicate GhNormActualFrame / ghNormActualFrame_m (R I H B P S β D t) in M using Z, J, K, Z.1 :=
  ⟪H ⊆ R ∧ B ⊆ R ∧ (∀ Y, Y ∈ P ↔ Y ⊆ R ∧ GhRed_d(R,I,Y,B)) ∧
    (∃ p, pair_sat_l(p,P,R) ∧ tc_sat_l(p,S)) ∧
    (KP.ord0_sat_l(β) ∧ Relative.ja_value_sat_l(S,β,D)) ∧ KP.ord0_sat_l(t) ∧ t ∈ D ∧ R ⊆ D⟫

set_predicate GhNormActualRaw / ghNormActualRaw_m (w R I x f g H B β t) in M using Z, J, K, Z.1, eval :=
  ⟪GhNormAdmittedPass(w,R,I,x,f,g,H) ∧ ∃ P S D T L G,
    GhNormActualFrame(R,I,H,B,P,S,β,D,t) ∧ GhNormChartBase(w,R,f,g,T,L,G) ∧
    GhNormChartTags(w,R,f,g,H,L,G,D,t) ∧ S ∈ T ∧ β ∈ T ∧
    ∃ A ∈ T, ∃ F ∈ T, ∃ W ∈ T, ja_cert_sat_l(S,A,F,W) ∧ β ∈ A ∧ rd_entry0_sat_l(β,D,F)⟫

end UltimateL.Intro.RankMarker