import UltimateL_WoodinGHSelectedDecoder
import UltimateL_WoodinGHTraceScope

/-!
A single presentation at a failed real contradicts the selection gap.
The source need only be supplied for that real and any closed decoder.
-/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse

def GhUnpresentedTests : Prop :=
  ∃ (V : Structure.{0}) (C : V.Models ZFC),
    (∃ h : Nat → V.Domain, Function.Surjective h) ∧ V.SatisfiesSentence traceSentence ∧ Ultimate (ZFC.models_zf_l C) ∧
    ∃ w R Γ A S, Baire_d (pairs C) w R ∧ TopGamma (M := V) w R Γ ∧ V.mem A Γ ∧
      ∃ s : Seed (M := V) A R S,
      let D := ZFC.models_zf_l C
      let B := la_model_zf_l S D s.transitive
      let L := relativeModel D S
      let U := s.real D
      let HZ := ZFC.models_zf_l (hod_zfc B)
      ∃ d : RankCut HZ, ∃ k : (d.model HZ).Models ZFC,
      let K := d.model HZ
      Equiv V K ∧ Ultimate (ZFC.models_zf_l k) ∧
      K.SatisfiesSentence traceSentence ∧
      ∃ v r P, Baire_d (pairs k) v r ∧ GhFailureSet k v r P ∧
        UniversalBaire (M := K) v r P ∧ (∃ x, K.mem x P) ∧
        Baire_d (kp_pair_l (ZF.modelsKP B)) v.val.val U ∧
        ∃ θ, Theta (kp_pair_l (ZF.modelsKP B)) U θ ∧
        ∀ x, K.mem x P → ∀ f g, Kc_index_d (pairs k) v f g →
          (∃ E, L.MemberSubset E U ∧ GhFixedGoal (M := L) x.val.val f.val.val g.val.val E U) ∧
          ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) E,
            Rt_truth_d E U (ghTraceReal φ cl) (fun j => [x.val.val,f.val.val,g.val.val].get j) →
            ¬ GhPresented B v.val.val U θ E


set_option maxHeartbeats 3300000 in
theorem gh_unpresented_of_selection_gap (gap : GhSelectionGap) :
    GhUnpresentedTests := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,eq,uk,tk,v,r,P,low,read,ubP,ne,up,all⟩ := gap
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨θ,th⟩ := theta_exists B U
  refine ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,eq,uk,tk,v,r,P,low,read,ubP,ne,up,θ,th,?_⟩
  intro x xp f g idx
  obtain ⟨start,_⟩ := all x xp f g idx
  refine ⟨start,?_⟩
  intro φ cl Y yes pres
  obtain ⟨xr,fail⟩ := (read x).mp xp
  have countH := gh_count_submodel (V := V) (N := hod_model_l B) cnt
    (fun a => a.val.val) (fun _ _ h => Subtype.ext (Subtype.ext h))
  apply fail
  apply gh_pass_of_selected_decoder B d k countH uk.woodins tk low up xr idx
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl B
  have arg (z : (d.model HZ).Domain) (zr : (d.model HZ).mem z r) : L.mem z.val.val U :=
    real_image B i.inj i.full HZ lower up (x := z.val) zr
  have vs : ∀ j, L.mem ([x.val.val,f.val.val,g.val.val].get j) U :=
    Fin.cases (arg x xr)
      (Fin.cases (arg f ((low.2 f).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.fst)))
      (Fin.cases (arg g ((low.2 g).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.snd)))
        (fun j => j.elim0)))
  have vo : ∀ j, Od_d (M := L) ([x.val.val,f.val.val,g.val.val].get j) :=
    Fin.cases (hod_od_l x.val.property) (Fin.cases (hod_od_l f.val.property)
      (Fin.cases (hod_od_l g.val.property) (fun j => j.elim0)))
  obtain ⟨E,_,pass,pos,hits⟩ := gh_traced_selection V C cnt u.woodins tr real sub ub t
    v.val r.val lower up x.val.val f.val.val g.val.val vs vo θ th
    (ghTraceReal φ cl) Y pres yes
  have height := gh_trace_height V C cnt u.woodins tr real sub ub t v.val θ up th
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have systems := gh_negative_of_positive B d k lower.1 uk.woodins th.1 height
    (gh_relative_dc C real sub t _ up.1) up.1 (gh_cofinal_weak B up ad th) pos
  exact ⟨φ,cl,E,pass,hits,E,fun _ _ => Iff.rfl,systems⟩

theorem gh_separation_of_no_unpresented_tests (no : ¬ GhUnpresentedTests) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_selection_gap (fun gap => no (gh_unpresented_of_selection_gap gap))

#print axioms gh_unpresented_of_selection_gap
#print axioms gh_separation_of_no_unpresented_tests
end UltimateL.Intro.RankMarker
