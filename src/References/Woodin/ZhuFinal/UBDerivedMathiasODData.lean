import UBDerivedStemStrategicCone
import UBDerivedActualWoodinSource
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3500000

include Z in
theorem vp_finite_stems_od {w D F p : M.Domain}
    (hw:M.IsOmega w) (do':Ob_d p D) (space:Fseq_space_d J w D F) : Ob_d p F := by
  let φ : UnarySchema 2 := ⟨closedₛ fseq_space_m (𝒞:=kpair_convention_l) (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨fun i=>[w,D].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (hw.isOrdinal K)) (Fin.cases do' (fun i=>i.elim0)))
  intro X
  have read : φ.denote ρ X↔Fseq_space_d J w D X := by
    simp only [φ,schema_eval,fseq_space_sat_l J Z.1]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X F (fun s=>(h s).trans (space s).symm),fun eq=>eq.symm ▸ space⟩

set_predicate VpMathiasSet / vpMathiasSet_m (w F D U P) in M using Z,Z.1,J :=
  ⟪∀p,p∈P↔MathiasCondition(w,F,D,U,p)⟫

set_predicate VpMathiasOrdered / vpMathiasOrdered_m (P L) in M using Z,Z.1,J :=
  ⟪∀a,a∈L↔∃p∈P,∃q∈P,kpair0_sat_l(a,p,q)∧MathiasOrder(p,q)⟫

include Z in
theorem vp_mathias_conditions_od {w F D U P p : M.Domain}
    (hw:M.IsOmega w) (fo:Ob_d p F) (do':Ob_d p D) (uo:Ob_d p U)
    (pr:∀a,M.mem a P↔MathiasCondition Z w F D U a) : Ob_d p P := by
  let φ : UnarySchema 4 := ⟨closedₛ vpMathiasSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[w,F,D,U].get i,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (Fin.cases (ob_ordinal_l Z p (hw.isOrdinal K))
    (Fin.cases fo (Fin.cases do' (Fin.cases uo (fun i=>i.elim0)))))
  intro X
  have read : φ.denote ρ X↔VpMathiasSet Z w F D U X := by
    simp only [φ,schema_eval,vpMathiasSet_sat_l Z]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X P (fun a=>(h a).trans (pr a).symm),
    fun eq=>eq.symm ▸ pr⟩

include Z in
theorem vp_mathias_order_od {P L p : M.Domain} (po:Ob_d p P)
    (pr:VpMathiasOrdered P L) : Ob_d p L := by
  let φ : UnarySchema 1 := ⟨closedₛ vpMathiasOrdered_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _=>P,fun _=>p⟩
  apply ob_closed_l Z p φ ρ (fun _=>po)
  intro X
  have read : φ.denote ρ X↔VpMathiasOrdered P X := by
    simp only [φ,schema_eval,vpMathiasOrdered_sat_l Z]
    rfl
  exact read.trans ⟨fun h=>Z.1.eq_of_same_members X L (fun a=>(h a).trans (pr a).symm),
    fun eq=>eq.symm ▸ pr⟩

include Z in
/-- Actual Mathias data used by the same inverse construction, with
the original seed as OD parameter and the whole finite-stem tree as
its genuine greatest condition. -/
theorem vp_mathias_od_data {w R S : M.Domain} (real:Baire_d J w R) :
    ∃D U F P L b o, RelDegreeSpace R S D∧RelMartin R S D U∧Fseq_space_d J w D F∧
      Cond_order_d M P L P∧(∀p,M.mem p P↔MathiasCondition Z w F D U p)∧
      (∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)∧
      M.mem b P∧(∀x,¬M.mem x o)∧M.mem o F∧
      Ob_d S F∧Ob_d S P∧Ob_d S L∧Ob_d S b∧
      (∀q,M.mem q P→Rd_entry_d q b L) := by
  obtain ⟨D,deg⟩ := relative_degree_space Z R S
  obtain ⟨U,mu⟩ := relative_martin_exists Z R S D
  obtain ⟨F,space⟩ := KP.fseq_space_exists_l K (ZF.exists_powerSet Z) real.1 D
  obtain ⟨P,L₀,O₀,pc,order₀⟩ := mathias_poset Z (w:=w) (F:=F) (X:=D) (U:=U)
  obtain ⟨Q,qp⟩ := ZF.exists_cartesianProduct Z J P P
  obtainₛ L,lr := ⟪a∈Q | ∃p∈P,∃q∈P,kpair0_sat_l(a,p,q)∧MathiasOrder(p,q)⟫
  have lp : VpMathiasOrdered P L := fun a=>⟨fun al=>((lr a).mp al).2,fun h=>by
    obtain ⟨p,pp,q,qq,pair,pq⟩ := h
    exact (lr a).mpr ⟨(qp a).mpr ⟨p,pp,q,qq,pair⟩,p,pp,q,qq,pair,pq⟩⟩
  have order p q : Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q := by
    constructor
    · rintro ⟨a,pair,al⟩
      obtain ⟨p',pp,q',qq,pair',pq⟩ := (lp a).mp al
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨pp,qq,pq⟩
    · rintro ⟨pp,qq,pq⟩
      obtain ⟨a,pair⟩ := J.total p q
      exact ⟨a,pair,(lp a).mpr ⟨p,pp,q,qq,pair,pq⟩⟩
  have O : Cond_order_d M P L P :=
    ⟨fun p pp=>(order p p).mpr ((order₀ p p).mp (O₀.refl p pp)),
      fun p q r pp qq rr pq qr=>(order p r).mpr ((order₀ p r).mp
        (O₀.trans p q r pp qq rr ((order₀ p q).mpr ((order p q).mp pq))
          ((order₀ q r).mpr ((order q r).mp qr)))),
      fun p pp pq=>O₀.zero p pp ((order₀ p P).mpr ((order p P).mp pq))⟩
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have of' : M.mem o F := (space o).mpr ⟨o,ow,ds_empty_fun_l J (X:=D) oe⟩
  have Du : M.mem D U := (mu D).mpr ⟨fun _ h=>h,by
    obtain ⟨r,rr,_,_,_⟩ := UltimateL.Intro.Remark44.distinct Z real
    exact ⟨r,rr,fun y yr d _ deg'=> (deg d).mpr ⟨y,yr,deg'⟩⟩⟩
  have tree : MathiasTree Z w F D U o F :=
    ⟨of',of',fun _ sf=>⟨sf,.inr (fun x h=>(oe x h).elim)⟩,
      fun _ _ _ qf _=>qf,fun s sf _=>⟨D,Du,fun d=>⟨fun dd=>by
        obtain ⟨n,nw,sn⟩ := (space s).mp sf
        obtain ⟨t,tf,ve⟩ := arena_move_exists Z real.1 space nw sn dd
        exact ⟨dd,t,tf,tf,ve⟩,fun h=>h.1⟩⟩⟩
  obtain ⟨b,bpair⟩ := J.total o F
  have bp := (pc b).mpr ⟨o,F,bpair,tree⟩
  have ro := baire_is_ob Z (p:=S) real
  have so := ob_parameter_l Z S
  have do' := degree_space_is_ob Z ro so deg
  have uo := degree_measure_is_ob Z ro so do' mu
  have fo := vp_finite_stems_od Z real.1 do' space
  have po := vp_mathias_conditions_od Z real.1 fo do' uo pc
  have lo := vp_mathias_order_od Z po lp
  have oo : Ob_d S o := ob_ordinal_l Z S ((real.1.isOrdinal K).mem ow)
  refine ⟨D,U,F,P,L,b,o,deg,mu,space,O,pc,order,bp,oe,of',fo,po,lo,ob_pair_l Z S oo fo bpair,?_⟩
  intro q qq
  obtain ⟨t,C,pair,ct⟩ := (pc q).mp qq
  exact (order q b).mpr ⟨qq,bp,t,C,o,F,pair,bpair,fun x h=>(oe x h).elim,
    fun x h=>(ct.2.2.1 x h).1⟩

#print axioms vp_finite_stems_od
#print axioms vp_mathias_conditions_od
#print axioms vp_mathias_order_od
#print axioms vp_mathias_od_data
end UltimateL.HODSeat.RelativeDegree.Vopenka
