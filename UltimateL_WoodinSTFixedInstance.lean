import UltimateL_WoodinSTTraceAntecedent
import UltimateL_WoodinGHUnionMartin
import UltimateL_WoodinGHSteelTrangRealHull

/-! The exact finite instance still needed from Steel--Trang Theorem 1.
This is a conditional reduction, not a proof of that theorem. The source
is a syntactic ZFAD derivation. No soundness leap from transitive models
to arbitrary models is involved. The instance mentions no marked graph
among its parameters and does not assume any witness is Suslin. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable (σ : UnarySchema 4) in
set_option maxHeartbeats 6700000 in
set_predicate GhSTDown / ghSTDown_m () bound in M using Z, Z.1, K, J, σ :=
  ⟪∀ w R f g U, baire_sat_l(w,R) → GhParameterIndex(w,f,g) → GhSCSUniverse(w,R,f,g,U) →
    ∀ a ∈ U, ∀ b ∈ U, ∀ c ∈ U, ∀ d ∈ U,
    (∃ y, pred_anchor_l (rowₛ[a,b,c,d] , y, a)) →
    ∃ y ∈ U, pred_anchor_l (rowₛ[a,b,c,d] , y, a)⟫

/-- For a bounded matrix this is the downward half of a single
Σ₁ instance, universally closed over four arbitrary parameters of M_S. -/
noncomputable def ghSTInstance (p : Formula 1 5) (cl : p.FreeClosed) : Sentence :=
  Sentence.ofFormula (.imp ghSTNatural_m (ghSTDown_m ⟨closedₛ[cl] p⟩))
    ⟨ghSTNatural_m_freeClosed,ghSTDown_m_freeClosed _⟩

set_option maxHeartbeats 3600000 in
theorem gh_st_down_witness (p : Formula 1 5) (cl : p.FreeClosed)
    (pr : Derives ZFAD (ghSTInstance p cl))
    (ad : M.Models ZFAD) (nat : M.SatisfiesSentence ghSTNaturalSentence)
    {w R f g U a b c d : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (un : GhSCSUniverse Z w R f g U)
    (au : M.mem a U) (bu : M.mem b U) (cu : M.mem c U) (du : M.mem d U)
    (start : Formula.satisfies (ghSCSEnv (M:=M) a b c d) (.existsE p)) :
    ∃ y, M.mem y U ∧ Formula.satisfies ((ghSCSEnv (M:=M) a b c d).push y) p := by
  let σ : UnarySchema 4 := ⟨closedₛ[cl] p⟩
  let η : Env M 0 := ⟨Fin.elim0,fun _ => R⟩
  have rule : Formula.satisfies η (.imp ghSTNatural_m (ghSTDown_m σ)) :=
    (FirstOrderSemantics.sound_l ad pr) (fun _ => R)
  have hit := (ghSTDown_sat_l Z σ η).mp ((Formula.satisfies_imp_iff ..).mp rule (nat (fun _ => R)))
    w R f g U real ⟨idx.fst,idx.snd,idx.read⟩ un a au b bu c cu d du
  obtain ⟨y,hy⟩ := (Formula.satisfies_exists_iff ..).mp start
  simp only [σ,schema_read] at hit
  let ρ : Env M 4 := ⟨Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))),fun _ => a⟩
  have same (t : M.Domain) : (ρ.push t).bound = ((ghSCSEnv (M:=M) a b c d).push t).bound := by
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun j => j.elim0))))) i
  obtain ⟨z,zu,pass⟩ := hit ⟨y,(Formula.closed_env_l p cl (same y)).mpr hy⟩
  exact ⟨z,zu,(Formula.closed_env_l p cl (same z)).mp pass⟩

/-- Check truth in the literal quotient union, not just ambient truth
of a formula with some element of U as a witness. -/
theorem gh_st_down_truth (p : Formula 1 5) (cl : p.FreeClosed) (delta : p.IsDelta0)
    (pr : Derives ZFAD (ghSTInstance p cl))
    (ad : M.Models ZFAD) (nat : M.SatisfiesSentence ghSTNaturalSentence)
    {w R f g U a b c d : M.Domain} (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (un : GhSCSUniverse Z w R f g U)
    (au : M.mem a U) (bu : M.mem b U) (cu : M.mem c U) (du : M.mem d U)
    (start : Formula.satisfies (ghSCSEnv (M:=M) a b c d) (.existsE p)) :
    Formula.satisfies (ghSCSEnv (M:=rt_model_l U ⟨⟨a,au⟩⟩) ⟨a,au⟩ ⟨b,bu⟩ ⟨c,cu⟩ ⟨d,du⟩)
      (.existsE p) := by
  obtain ⟨y,yu,pass⟩ := gh_st_down_witness Z p cl pr ad nat real idx un au bu cu du start
  let ne : Nonempty {y // M.mem y U} := ⟨⟨a,au⟩⟩
  let ρ := ghSCSEnv (M:=rt_model_l U ne) ⟨a,au⟩ ⟨b,bu⟩ ⟨c,cu⟩ ⟨d,du⟩
  refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨y,yu⟩,?_⟩
  refine (rt_model_delta_l (gh_parameter_transitive Z un) ne delta (ρ.push ⟨y,yu⟩)).mpr ?_
  refine (Formula.closed_env_l p cl ?_).mpr pass
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (fun j => j.elim0))))) i

/-- There is only one formula in the required proof obligation. It is
a theorem of ZFAD that one seeks, *not* a new axiom of the object theory. -/
noncomputable def ghSTFixedInstance : Sentence := ghSTInstance ghSCSBody gh_scs_body_closed

theorem gh_trace_marked_of_st_instance (pr : Derives ZFAD ghSTFixedInstance) :
    GhTraced fun {L} B R => ∀ w x f g,
      Baire_d (kp_pair_l (ZF.modelsKP B)) w R → L.mem x R →
      Kc_index_d (kp_pair_l (ZF.modelsKP B)) w f g → GhMarkedSCSBasis B w R x f g := by
  intro V C cnt pc tr v R A S outer sub ub t D w x f g real xr idx start
  let W := la_model_zf_l S D t.transitive
  obtain ⟨ad,nat⟩ := gh_trace_st_natural V C cnt pc tr outer sub ub t
  obtain ⟨⟨det,_,z,_,nr,_,dc,_⟩,_⟩ := (gh_st_natural_iff W real).mp ⟨ad,nat⟩
  obtain rfl : z=w := nr.1.eq_l W.1 real.1
  obtain ⟨U,un⟩ := gh_parameter_universe W real idx
  obtain ⟨rt,xt,ft,gt⟩ := gh_parameter_members W real idx un xr
  exact (gh_union_marked_iff W real idx det dc un rt xt ft gt).mp
    (gh_st_down_truth W ghSCSBody gh_scs_body_closed gh_scs_body_bounded pr ad nat real idx un
      rt xt ft gt ((gh_scs_ambient_truth W).mpr start))

theorem gh_separation_of_st_fixed_instance (pr : Derives ZFAD ghSTFixedInstance) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_marked_scs_martin (gh_trace_marked_of_st_instance pr) gh_martin_relative_scs

#print axioms gh_st_down_witness
#print axioms gh_st_down_truth
#print axioms gh_trace_marked_of_st_instance
#print axioms gh_separation_of_st_fixed_instance
end UltimateL.Intro.RankMarker
