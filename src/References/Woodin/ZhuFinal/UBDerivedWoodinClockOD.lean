import UBDerivedWoodinClockDense
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1700000

include Z in
theorem vp_first_graph_truth {S D B G : M.Domain} (graph : VpFirstGraph Z S D B G)
    (d a : M.Domain) :
    Rd_entry_d d a G ↔ M.mem d D∧Formula.satisfies
      (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
      (vp_rel_first_cut_m (.bound 0) (.bound 1) (.bound 2)) := by
  obtain ⟨U,seed⟩ := seed_exists Z S d
  let ρ : Env M 3 := ⟨fun i=>[S,d,a].get i,fun _=>S⟩
  have read := vp_rel_first_cut_read Z ρ (.bound 0) (.bound 1) (.bound 2) seed
  constructor
  · intro da
    exact ⟨graph.1.input_mem_of_pairMember da,read.mpr (graph.2 d a da U seed)⟩
  · rintro ⟨dd,truth⟩
    obtain ⟨y,eq,cut⟩ := read.mp truth
    obtain ⟨a',_,da'⟩ := graph.1.2.2 d dd
    obtain ⟨z,zeq,cut'⟩ := graph.2 d a' da' U seed
    have yz := vp_first_hartogs_unique (la_model_zf_l U Z seed.transitive) cut cut'
    have aa' : a=a' := eq.symm.trans ((congrArg Subtype.val yz).trans zeq)
    exact aa'.symm ▸ da'

noncomputable def vp_first_graph_def_m : Formula 1 3 :=
  .forallE (.iff (.mem .newest (.bound 1)) (.existsE (.existsE (.conj
    (kpair0_m (.bound 2) (.bound 1) .newest)
    (.conj (.mem (.bound 1) (.bound 5))
      (vp_rel_first_cut_m (.bound 4) (.bound 1) .newest))))))

theorem vp_first_graph_def_closed : vp_first_graph_def_m.FreeClosed :=
  ⟨⟨rfl,rfl⟩,⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,vp_rel_first_cut_closed _ _ _ rfl rfl rfl⟩⟩

include Z in
theorem vp_first_graph_def_read (S D X : M.Domain) :
    Formula.satisfies (⟨fun i=>[X,S,D].get i,fun _=>S⟩ : Env M 3) vp_first_graph_def_m ↔
    ∀p,M.mem p X↔∃d a,KPair_d M p d a∧M.mem d D∧
        Formula.satisfies (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
          (vp_rel_first_cut_m (.bound 0) (.bound 1) (.bound 2)) := by
  let ρ : Env M 3 := ⟨fun i=>[X,S,D].get i,fun _=>S⟩
  have same p d a :
      Formula.satisfies (((ρ.push p).push d).push a)
        (vp_rel_first_cut_m (.bound 4) (.bound 1) .newest) ↔
      Formula.satisfies (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
        (vp_rel_first_cut_m (.bound 0) (.bound 1) (.bound 2)) := by
    obtain ⟨U,seed⟩ := seed_exists Z S d
    have left := vp_rel_first_cut_read Z (((ρ.push p).push d).push a) (.bound 4) (.bound 1) .newest seed
    have right := vp_rel_first_cut_read Z (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
      (.bound 0) (.bound 1) (.bound 2) seed
    exact left.trans right.symm
  simp only [vp_first_graph_def_m,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,kpair0_sat_l Z.1]
  exact forall_congr' fun p=>iff_congr Iff.rfl (exists_congr fun d=>exists_congr fun a=>
    and_congr Iff.rfl (and_congr Iff.rfl (same p d a)))

include Z in
theorem vp_first_graph_od {S D B G : M.Domain} (graph : VpFirstGraph Z S D B G)
    (do' : Ob_d S D) : Ob_d S G := by
  let φ : UnarySchema 2 := ⟨closedₛ[vp_first_graph_def_closed] vp_first_graph_def_m⟩
  let ρ : Env M 2 := ⟨fun i=>[S,D].get i,fun _=>S⟩
  have law p : M.mem p G↔∃d a,KPair_d M p d a∧M.mem d D∧
      Formula.satisfies (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
      (vp_rel_first_cut_m (.bound 0) (.bound 1) (.bound 2)) := by
    constructor
    · intro pg
      obtain ⟨d,a,pair⟩ := graph.1.1.1 p pg
      exact ⟨d,a,pair,(vp_first_graph_truth Z graph d a).mp ⟨p,pair,pg⟩⟩
    · rintro ⟨d,a,pair,dd,read⟩
      obtain ⟨q,qp,qg⟩ := (vp_first_graph_truth Z graph d a).mpr ⟨dd,read⟩
      exact kpair_unique_l M Z.1 qp pair ▸ qg
  have read X : φ.denote ρ X ↔ ∀ p,M.mem p X↔∃d a,KPair_d M p d a∧M.mem d D∧
      Formula.satisfies (⟨fun i=>[S,d,a].get i,fun _=>S⟩ : Env M 3)
        (vp_rel_first_cut_m (.bound 0) (.bound 1) (.bound 2)) := by
    have cmp : Formula.satisfies (ρ.push X) vp_first_graph_def_m ↔
        Formula.satisfies (⟨fun i=>[X,S,D].get i,fun _=>S⟩ : Env M 3) vp_first_graph_def_m :=
      Formula.closed_env_l _ vp_first_graph_def_closed (funext fun i=>
        Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j=>j.elim0))) i)
    simp only [φ,schema_eval]
    exact cmp.trans (vp_first_graph_def_read Z S D X)
  refine ob_closed_l Z S φ ρ ?_ ?_
  · exact Fin.cases (ob_parameter_l Z S) (Fin.cases do' (fun i=>i.elim0))
  · intro X
    exact (read X).trans ⟨fun h=>Z.1.eq_of_same_members _ _ fun p=>(h p).trans (law p).symm,fun eq=>eq.symm ▸ law⟩

include Z in
theorem vp_stem_clock_table_od {S w G F lam H : M.Domain}
    (hw:M.IsOmega w) (ol:M.IsOrdinal lam)
    (Fo:Ob_d S F) (Go:Ob_d S G)
    (hf:M.IsSetFunctionFromTo J H F lam)
    (hr:∀s a,Rd_entry_d s a H↔M.mem s F∧VpStemClockMin Z S w G s lam a) : Ob_d S H := by
  let φ : UnarySchema 5 := ⟨closedₛ[⟨⟨rfl,rfl⟩,⟨kpair0_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨rfl,rfl⟩,vp_stem_clock_min_closed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩⟩]
    .forallE (.iff (.mem .newest (.bound 1)) (.existsE (.existsE (.conj
      (kpair0_m (.bound 2) (.bound 1) .newest)
      (.conj (.mem (.bound 1) (.bound 8))
        (vp_stem_clock_min_m (.bound 4) (.bound 5) (.bound 6) (.bound 1) (.bound 7) .newest))))))⟩
  let ρ : Env M 5 := ⟨fun i=>[S,w,G,lam,F].get i,fun _=>S⟩
  have read X : φ.denote ρ X ↔ ∀ p,M.mem p X↔∃s a,KPair_d M p s a∧M.mem s F∧
      VpStemClockMin Z S w G s lam a := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,vp_stem_clock_min_read Z]; rfl
  have law p : M.mem p H↔∃s a,KPair_d M p s a∧M.mem s F∧VpStemClockMin Z S w G s lam a := by
    constructor
    · intro pH
      obtain ⟨s,a,pair⟩ := hf.1.1 p pH
      exact ⟨s,a,pair,(hr s a).mp ⟨p,pair,pH⟩⟩
    · rintro ⟨s,a,pair,sF,read⟩
      obtain ⟨q,qp,qH⟩ := (hr s a).mpr ⟨sF,read⟩
      exact kpair_unique_l M Z.1 qp pair ▸ qH
  exact ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S) (Fin.cases
    (ob_ordinal_l Z S (hw.isOrdinal K)) (Fin.cases Go (Fin.cases
    (ob_ordinal_l Z S ol) (Fin.cases Fo (fun i=>i.elim0)))))) fun X=>
    (read X).trans ⟨fun h=>Z.1.eq_of_same_members _ _ fun p=>(h p).trans (law p).symm,fun eq=>eq.symm ▸ law⟩

#print axioms vp_first_graph_od
#print axioms vp_stem_clock_table_od
end UltimateL.HODSeat.RelativeDegree.Vopenka
