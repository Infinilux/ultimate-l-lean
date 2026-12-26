import ColumnReadyRelativeObPick
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

set_predicate VpChosenRelRow / vp_chosen_rel_row_m (V P C D G z) in M satisfies vp_chosen_rel_row_read :=
  ⟪∃y∈G,∃a∈D,kpair0_sat_l(z,y,a)∧VpChosenRelOb(V,P,C,D,y,a)⟫
theorem vp_chosen_rel_row_delta {n} (V P C D G z : Term n) :
    (vp_chosen_rel_row_m V P C D G z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (vp_chosen_rel_ob_delta ..)))

/-- Actual canonical relative choice inside the original Ready carrier.
All eligible local candidates are compared by a bounded genuine
Jensen-height/ordinal-definition cell. The entire output function is
a true element of U; arbitrary global OD-code evaluation is avoided. -/
theorem vp_ready_relative_candidate_choice {w R A S U β κ l m F P D C G : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kc : M.IsInfiniteCardinal I w κ) (lc : M.IsCardinal I l)
    (mc : M.IsCardinal I m) (kl : M.mem κ l) (wl : M.mem w l) (lm : M.mem l m)
    (mb : M.mem m β) (fu : M.mem F U)
    (fn : M.IsSetFunctionFromTo I F R m) (fo : M.IsSetSurjectiveOnto I F R m)
    (pu : M.mem P U) (ps : M.MemberSubset P κ) (du : M.mem D U) (cu : M.mem C U) (gu : M.mem G U)
    (gr : M.MemberSubset G R)
    (small : ∀a,M.mem a D→∃B,M.TransitiveSet B∧M.mem a B∧M.CardinalLessOrEqual I B κ)
    (yes : ∀y,M.mem y G→∃a,M.mem a D∧Rd_entry_d y a C∧∃T,Seed (M:=M) P y T∧La_d T a) :
    ∃H,M.mem H U∧M.IsSetFunctionFromTo I H G D∧
      ∀y a,Rd_entry_d y a H→Rd_entry_d y a C∧∃T,Seed (M:=M) P y T∧La_d T a := by
  obtain ⟨V,vu,vt,envelope⟩ :=
    vp_ready_contains_small_transitive Z real ad seed lim lev su ready mc lm mb fu fn fo
  let rf y (yg : M.mem y G) := fn0_of_function_l K ((real.2 y).mp (gr y yg))
  have ch y (yg : M.mem y G) : ∃a,VpChosenRelOb V P C D y a := by
    obtain ⟨a,ad,ya,T,t,la⟩ := yes y yg
    obtain ⟨B,bt,ab,bs⟩ := small a ad
    obtain ⟨b,q,cell⟩ := vp_rel_ob_cell_exists Z real.1 kc lc kl wl ps (rf y yg)
      t la bt ab bs vt envelope
    exact vp_chosen_rel_exists Z ⟨a,b,q,ad,ya,cell⟩
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qu,prod⟩ := rud.exists_l K .prod gu du gu
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ vp_chosen_rel_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ vp_chosen_rel_row_delta .. }
  let ρ : Env M 5 := ⟨fun i=>[V,P,C,D,G].get i,fun _=>P⟩
  obtain ⟨H,hu,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qu φ ρ
    (Fin.cases vu (Fin.cases pu (Fin.cases cu (Fin.cases du (Fin.cases gu (fun i=>i.elim0))))))
  have row z : M.mem z H↔M.mem z Q∧VpChosenRelRow V P C D G z := by
    rw [read];simp only [schema_read,φ]
    rw [vp_chosen_rel_row_read Z.1 Z];rfl
  have edge y a : Rd_entry_d y a H↔M.mem y G∧VpChosenRelOb V P C D y a := by
    constructor
    · rintro ⟨z,ya,zh⟩
      obtain ⟨_,y',yg,a',ad,ya',ch⟩ := (row z).mp zh
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ya ya'
      exact ⟨yg,ch⟩
    · rintro ⟨yg,ch⟩
      obtain ⟨z,ya⟩ := I.total y a
      exact ⟨z,ya,(row z).mpr ⟨(prod z).mpr ⟨y,a,yg,ch.1,ya⟩,y,yg,a,ch.1,ya,ch⟩⟩
  have total y (yg : M.mem y G) : ∃a,M.mem a D∧Rd_entry_d y a H := by
    obtain ⟨a,sel⟩ := ch y yg
    exact ⟨a,sel.1,(edge y a).mpr ⟨yg,sel⟩⟩
  have hf : M.IsSetFunctionFromTo I H G D := by
    refine ⟨⟨?_,?_⟩,?_,total⟩
    · intro z zh
      obtain ⟨_,y,_,a,_,ya,_⟩ := (row z).mp zh
      exact ⟨y,a,ya⟩
    · intro y a b ya yb
      obtain ⟨yg,sa⟩ := (edge y a).mp ya
      exact vp_chosen_rel_unique Z real.1 kc lc kl vt envelope ps (rf y yg) sa ((edge y b).mp yb).2
    · intro y
      exact ⟨fun yg=>by obtain ⟨a,_,ya⟩ := total y yg;exact ⟨a,ya⟩,
        fun ⟨a,ya⟩=>((edge y a).mp ya).1⟩
  refine ⟨H,hu,hf,?_⟩
  intro y a ya
  obtain ⟨yg,ad,ca,b,_,q,_,cell,_,_⟩ := (edge y a).mp ya
  obtain ⟨T,_,p,_,B,_,ts,_,_,_,_,_,lev,_,_,ob⟩ := cell
  have t := (vp_bounded_seed_iff Z real.1 kc lc kl vt envelope ps (rf y yg)).mp ts
  obtain ⟨_,_,_,ab,_⟩ := vp_ob_in_iff.mp ob
  exact ⟨ca,T,t,b,B,lev,ab⟩

#print axioms vp_ready_relative_candidate_choice
end UltimateL.RouteCol

