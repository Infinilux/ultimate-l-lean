import UltimateL_WoodinGHVoteSolution

/-! A trace counterexample forces the same obstruction for every
alphabet below Θ in a single relative model. In the non-cover case,
any chart with presented columns must fail partial choice for one of
the actual queries of the fixed decoder. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative

def GhFailedSliceQuery (w R θ P G : M.Domain) (qs : List GhRealQuery) : Prop :=
  ∃ n U f X, M.mem n w ∧ Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧
    FilterZF.Cc_d w X U ∧ Od_d U ∧ Map (M := M) w R f ∧
    ∃ k, ∃ p : Rt_form_m (k+1), (⟨k,p⟩ : GhRealQuery) ∈ qs ∧
      ∃ v : Fin k → M.Domain, (∀ i, M.mem (v i) R) ∧
        ∃ A, M.mem A U ∧
        (∀ d, M.mem d A → ∃ Y, GhWordSlice (M := M) R G f d Y ∧
          GhPresented Z w R θ Y ∧ ∃ y, M.mem y R ∧ Rt_truth_d Y R p (Fin.cases y v)) ∧
        ¬ ∃ B h, M.mem B U ∧ M.MemberSubset B A ∧ M.IsSetFunction J h ∧ ∀ d, M.mem d B →
          ∃ y, Rd_entry_d d y h ∧ M.mem y R ∧ ∀ Y, GhWordSlice (M := M) R G f d Y →
            Rt_truth_d Y R p (Fin.cases y v)

include real ad dc in
set_option maxHeartbeats 2000000 in
theorem gh_failed_slice_query (th : Theta J R θ)
    (space : Fseq_space_d J w P D) (chart : M.IsSetFunction J G)
    (cover : ∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G)
    (cols : ∀ d, M.mem d D → ∀ A, GhChartColumn (M := M) R G d A → GhPresented Z w R θ A)
    {qs} (bad : ¬ GhChartTests Z w R θ P qs) : GhFailedSliceQuery Z w R θ P G qs := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨D,G,space,chart,cover,cols,?_⟩
  rintro n U f nw ⟨X,xs,u,cc⟩ od map k p hp v vr ⟨A,au,all⟩
  apply Classical.byContradiction
  intro fail
  apply none
  refine ⟨n,U,f,X,nw,xs,u,cc,od,map,k,p,hp,v,vr,A,au,?_,?_⟩
  · intro d da
    have dd := gh_words_inside Z space nw xs d (u.1.1 A au d da)
    obtain ⟨Y,sl⟩ := gh_word_slice Z R G f d
    exact ⟨Y,sl,gh_presented_slice Z real ad dc th map (cols d dd) sl,all d Y da sl⟩
  · rintro ⟨B,h,bu,_,fn,sel⟩
    exact fail ⟨B,h,bu,fn,sel⟩

def GhVoteBarrier : Prop :=
  ∃ (M : Structure.{0}) (Z : M.Models ZF) (w R θ : M.Domain),
    let J₀ := kp_pair_l (ZF.modelsKP Z)
    Baire_d J₀ w R ∧ AD_d J₀ ∧ Dc_d J₀ w ∧ Theta J₀ R θ ∧
    (∃ a S I, M.MemberSubset a R ∧ Seed (M := M) a R S ∧ (∀ y, La_d S y) ∧
      Fseq_space_d J₀ w w I ∧ GhDegreeMinimum Z R I) ∧
    (∃ v : Fin 3 → M.Domain, (∀ i, M.mem (v i) R ∧ Od_d (v i)) ∧
      (∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal decode decode_closed) v) ∧
      ∀ (φ : Formula 1 2) (cl : φ.FreeClosed) Y, Rt_truth_d Y R (ghTraceReal φ cl) v →
        ¬ GhPresented Z w R θ Y) ∧
    ∀ P, M.mem P θ → ¬ GhMeasureCover Z w R P →
      ¬ GhChartTests Z w R θ P (ghRealQueries (ghTraceReal decode decode_closed)) ∧
      ∀ D G, Fseq_space_d J₀ w P D → M.IsSetFunction J₀ G →
        (∀ A, M.MemberSubset A D → ∃ y, M.mem y R ∧ Rd_entry_d y A G) →
        (∀ d, M.mem d D → ∀ A, GhChartColumn (M := M) R G d A → GhPresented Z w R θ A) →
        GhFailedSliceQuery Z w R θ P G (ghRealQueries (ghTraceReal decode decode_closed))

set_option maxHeartbeats 3000000 in
theorem gh_vote_barrier_of_tests (gap : GhUnpresentedTests) : GhVoteBarrier := by
  obtain ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩ := gap
  let D := ZFC.models_zf_l C
  let B := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc B)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  obtain ⟨⟨E,er,yes⟩,miss⟩ := all x xp f g idx
  have xr := ((read x).mp xp).1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl B
  have arg (z : (d.model HZ).Domain) (zr : (d.model HZ).mem z r) : L.mem z.val.val U :=
    real_image B i.inj i.full HZ lower up (x := z.val) zr
  have vs : ∀ j, L.mem ([x.val.val,f.val.val,g.val.val].get j) U :=
    Fin.cases (arg x xr)
      (Fin.cases (arg f ((low.2 f).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.fst)))
      (Fin.cases (arg g ((low.2 g).mpr (fn0_function_l (ZF.modelsKP (ZFC.models_zf_l k)) idx.snd)))
        (fun j => j.elim0)))
  let a : L.Domain := ⟨A,t.contains_left D⟩
  obtain ⟨s,hs⟩ := seed_exists B a U
  have complete : ∀ y : L.Domain, La_d s y := by
    have eqs : s.val = S := (hs.image D B (la_inner_l D t.transitive)).unique D t
    have id : s = (⟨S,la_seed_l S (ZF.models_kpi_l D)⟩ : L.Domain) := Subtype.ext eqs
    rw [id]
    exact la_model_all_l D t.transitive
  obtain ⟨I,idx'⟩ := ZF.fseq_space_exists_l (kp_pair_l (ZF.modelsKP B)) B up.1 v.val.val
  have mn : GhDegreeMinimum B U I :=
    gh_minimum_in_of_trace C cnt u.woodins tr real sub ub t _ I up idx'
  have vo : ∀ j, Od_d (M := L) ([x.val.val,f.val.val,g.val.val].get j) :=
    Fin.cases (hod_od_l x.val.property) (Fin.cases (hod_od_l f.val.property)
      (Fin.cases (hod_od_l g.val.property) (fun j => j.elim0)))
  refine ⟨L,B,v.val.val,U,θ,up,ad,dc,th,⟨a,s,I,fun y hy => sub y.val hy,hs,complete,idx',mn⟩,
    ⟨fun j => [x.val.val,f.val.val,g.val.val].get j,fun i => ⟨vs i,vo i⟩,
      ⟨E,er,yes⟩,miss⟩,?_⟩
  intro p pt no
  have bad : ¬ GhChartTests B v.val.val U θ p (ghRealQueries (ghTraceReal decode decode_closed)) := by
    intro tests
    obtain ⟨Y,pres,pass⟩ := gh_solution_of_chart B up ad dc (ghTraceReal decode decode_closed)
      (fun j => [x.val.val,f.val.val,g.val.val].get j) vs th pt no tests er yes
    exact miss decode decode_closed Y pass pres
  exact ⟨bad,fun _ _ space chart cover cols =>
    gh_failed_slice_query B up ad dc th space chart cover cols bad⟩

theorem gh_separation_of_no_vote_barrier (no : ¬ GhVoteBarrier) :
    Derives ultimateZFC (negative traceSentence) :=
  gh_separation_of_no_unpresented_tests (fun gap => no (gh_vote_barrier_of_tests gap))

#print axioms gh_separation_of_no_vote_barrier
#print axioms gh_failed_slice_query
#print axioms gh_vote_barrier_of_tests
end UltimateL.Intro.RankMarker
