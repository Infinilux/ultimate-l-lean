import UltimateL_WoodinGHLarsonDecodedFibre
import UltimateL_WoodinGHLarsonPointIncidence
import UltimateL_WoodinGHLarsonMeasureRestriction

/-! The numbered local arenas, four relation/name tables and the
inverse address graph are the six entries of one native coordinate.
The actual point-incidence table is formed by Separation from that
last entry and restricted only to a genuine cone. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonActualDegreeAtlas
    (w S R G E VSpace PSpace QSpace BSpace TSpace ESpace WSpace V PL QL BL TL EL VW : M.Domain) : Prop where
  av : Fn0_d G VSpace V
  pf : Fn0_d G PSpace PL
  qf : Fn0_d G QSpace QL
  bf : Fn0_d G BSpace BL
  tf : Fn0_d G TSpace TL
  ef : Fn0_d G ESpace EL
  wf : Fn0_d G WSpace VW
  wide : ∀ d δ, Rd_entry_d d δ VW ↔ M.mem d G ∧
    GhLarsonDegreeValue ghLarsonArithmeticSchema ⟨fun _ => w,fun _ => w⟩ S R d δ
  read : ∀ d A P Q B τ ep δ,
    Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
    Rd_entry_d d B BL → Rd_entry_d d τ TL → Rd_entry_d d ep EL → Rd_entry_d d δ VW →
    M.IsOrdinal A ∧ M.MemberSubset A δ ∧ (∃ a, M.mem a A) ∧
    GhLarsonNumberedLocal Z w A P Q B τ E ∧
    (∀ i p, Rd_entry_d i p ep → M.mem i A) ∧
    ∀ y, M.mem y d → M.mem y E → ∀ T,
      (∀ i, Rd_entry_d d i T ↔ ∃ p, Rd_entry_d i p ep ∧ M.mem y p) →
      GhLarsonLocalCodePoint (M:=M) A P Q B τ T y d

theorem gh_larson_actual_degree_atlas
    {w S R D G E A₀ ξ ν Words T H L F r : M.Domain}
    (real : Baire_d J w R) (degrees : GhSDegrees S R D)
    (good : ∀ d, M.mem d G → M.mem d D ∧ GhLarsonGoodArithmetic (M:=M) w S R d)
    (base : Seed (M:=M) S S A₀)
    (oξ : M.IsOrdinal ξ) (sξ : M.MemberSubset S ξ)
    (source : GhLarsonBooleanSource Z w R E ν Words T H L F r)
    (fields : La_d A₀ Words ∧ La_d A₀ T ∧ La_d A₀ H ∧ La_d A₀ L ∧ La_d A₀ F ∧ La_d A₀ r) :
    ∃ VSpace PSpace QSpace BSpace TSpace ESpace WSpace V PL QL BL TL EL VW,
      GhLarsonActualDegreeAtlas Z w S R G E VSpace PSpace QSpace BSpace TSpace ESpace WSpace V PL QL BL TL EL VW := by
  obtain ⟨_,Code,VSpace,PSpace,QSpace,BSpace,TSpace,ESpace,V,PL,QL,BL,TL,EL,_,
    code,vf,pf,qf,bf,tf,ef,pack⟩ := gh_larson_collect_atlas_on_good_arithmetic Z real
      degrees good base oξ sξ source.ordinal source.nodes fields.2
  obtain ⟨WSpace,VW,wf,wide⟩ := gh_larson_collect_good_omega_two Z real.1 degrees good
  refine ⟨VSpace,PSpace,QSpace,BSpace,TSpace,ESpace,WSpace,V,PL,QL,BL,TL,EL,VW,
    vf.1,pf.1,qf.1,bf.1,tf.1,ef.1,wf,wide,?_⟩
  intro d A P Q B τ ep δ da dp dq db dt de dw
  obtain ⟨t,dc,p⟩ := pack _ _ _ _ _ _ _ da dp dq db dt de
  obtain ⟨dg,wide⟩ := (wide d δ).mp dw
  obtain ⟨x,xr,dx⟩ := (degrees d).mp (good d dg).1
  exact gh_larson_read_numbered_degree Z real source base fields xr dx ((code d t).mp dc).2 wide p

namespace GhLarsonActualDegreeAtlas
variable {w S R G E VS PS QS BS TS ES WS V PL QL BL TL EL VW : M.Domain}
variable (chart : GhLarsonActualDegreeAtlas Z w S R G E VS PS QS BS TS ES WS V PL QL BL TL EL VW)
include chart

theorem narrow {d A δ : M.Domain} (da : Rd_entry_d d A V) (dw : Rd_entry_d d δ VW) :
    M.IsOrdinal A ∧ M.MemberSubset A δ ∧ (∃ a, M.mem a A) := by
  have dg := (chart.av.bound_l da).1
  obtain ⟨P,_,dp⟩ := chart.pf.2.1 d dg
  obtain ⟨Q,_,dq⟩ := chart.qf.2.1 d dg
  obtain ⟨B,_,db⟩ := chart.bf.2.1 d dg
  obtain ⟨τ,_,dt⟩ := chart.tf.2.1 d dg
  obtain ⟨ep,_,de⟩ := chart.ef.2.1 d dg
  obtain ⟨ord,sub,nz,_⟩ := chart.read d A P Q B τ ep δ da dp dq db dt de dw
  exact ⟨ord,sub,nz⟩

theorem ords {d A : M.Domain} (da : Rd_entry_d d A V) : M.IsOrdinal A := by
  obtain ⟨δ,_,dw⟩ := chart.wf.2.1 d (chart.av.bound_l da).1
  exact (chart.narrow Z da dw).1

theorem localRows {d A P Q B τ : M.Domain}
    (da : Rd_entry_d d A V) (dp : Rd_entry_d d P PL) (dq : Rd_entry_d d Q QL)
    (db : Rd_entry_d d B BL) (dt : Rd_entry_d d τ TL) :
    GhLarsonNumberedLocal Z w A P Q B τ E := by
  have dg := (chart.av.bound_l da).1
  obtain ⟨ep,_,de⟩ := chart.ef.2.1 d dg
  obtain ⟨δ,_,dw⟩ := chart.wf.2.1 d dg
  exact (chart.read d A P Q B τ ep δ da dp dq db dt de dw).2.2.2.1

theorem points {D U U' κ x : M.Domain}
    (mu : GhSCone (M:=M) R D U) (base : FilterZF.Base_d (ℳ:=M) D U)
    (gu : M.mem G U) (trace : GhVarFilterTrace (M:=M) G U U')
    (bounded : ∀ d A, Rd_entry_d d A V → M.MemberSubset A κ)
    (xr : M.mem x R) (xe : M.mem x E) :
    ∃ T C, M.mem C U' ∧ M.MemberSubset C G ∧
      ∀ d, M.mem d C → ∀ A P Q B τ,
        Rd_entry_d d A V → Rd_entry_d d P PL → Rd_entry_d d Q QL →
        Rd_entry_d d B BL → Rd_entry_d d τ TL →
        GhLarsonLocalCodePoint (M:=M) A P Q B τ T x d := by
  obtain ⟨T,_,hits⟩ := gh_larson_native_point_incidence_graph Z (D:=G) (κ:=κ) EL x
  obtain ⟨C₀,cu,cone⟩ := gh_s_cone_basic Z mu xr
  obtain ⟨C,cc,cg,ch⟩ := base.meet G C₀ gu cu
  refine ⟨T,C,(trace C).mpr ⟨cc,cg⟩,cg,?_⟩
  intro d dc A P Q B τ da dp dq db dt
  have dg := cg d dc
  obtain ⟨ep,_,de⟩ := chart.ef.2.1 d dg
  obtain ⟨δ,_,dw⟩ := chart.wf.2.1 d dg
  obtain ⟨_,_,_,_,domain,byPoint⟩ := chart.read d A P Q B τ ep δ da dp dq db dt de dw
  refine byPoint x ((cone d).mp (ch d dc)).2 xe T ?_
  intro i
  constructor
  · intro hit
    obtain ⟨_,_,g,p,dg',ip,xp⟩ := (hits d i).mp hit
    have eq := (fn0_function_l K chart.ef).1.2 d g ep dg' de
    exact ⟨p,eq ▸ ip,xp⟩
  · rintro ⟨p,ip,xp⟩
    exact (hits d i).mpr ⟨dg,bounded d A da i (domain i p ip),ep,p,de,ip,xp⟩
end GhLarsonActualDegreeAtlas

#print axioms gh_larson_actual_degree_atlas
#print axioms GhLarsonActualDegreeAtlas.points
end UltimateL.Intro.RankMarker
