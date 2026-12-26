import ColumnReadyCutPick
import UltimateL_WoodinGHPairMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2500000

private theorem codeDelta {n} (w f g x y p : Term n) : (ghCodePair_m w f g x y p).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

set_predicate VpCutUniversal / vp_cut_universal_m (w R f g ζ F G B H d) in M using Z.1 satisfies vp_cut_universal_read :=
  ⟪∃t∈R,∃r∈R,∃s∈R,∃c∈R,GhCodePair(w,f,g,r,s,c)∧GhCodePair(w,f,g,t,c,d)∧
    ∃i∈ζ,rd_entry0_sat_l(r,i,F)∧∃p∈B,kpair0_sat_l(p,i,s)∧
      ∃X∈G,rd_entry0_sat_l(p,X,H)∧ t∈X⟫
theorem vp_cut_universal_delta {n} (w R f g ζ F G B H d : Term n) :
    (vp_cut_universal_m w R f g ζ F G B H d).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (codeDelta ..)
    (.conj (codeDelta ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.existsMem _
      (.conj (kpair0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _))))))))))))

theorem vp_omitted_cut_no_surj {w R f g A S U β G Q γ rank ζ F : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su) (gU : M.mem G U)
    (rw : RankedWadge w R Q γ rank) (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ)
    (zγ : M.MemberSubset ζ γ)
    (cut : ∀ B,M.mem B G↔M.mem B Q∧∃i,M.mem i ζ∧Rd_entry_d B i rank)
    (all : ∀D,M.mem D U→M.MemberSubset D R→M.mem D G)
    (fU : M.mem F U) (ff : M.IsSetFunctionFromTo I F R ζ) (fo : M.IsSetSurjectiveOnto I F R ζ) :
    False := by
  obtain ⟨h,hU,hf,ho,hread⟩ := vp_wadge_cut_rank_in_ready Z real seed lim lev su ready gU rw zβ zγ cut
  obtain ⟨C,B,H,_,bU,hU',bc,Hf,pick⟩ := vp_wadge_cut_pick Z real idx ar seed lim lev su ready gU zβ hU hf ho
  have tr := ja_transitive_l S K₁ seed.transitive lev.2
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) rU
  have zU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 ζ zβ
  let φ : Delta0UnarySchema 9 :=
    { code := closedₛ vp_cut_universal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
        (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest
      delta0 := deltaₛ vp_cut_universal_delta .. }
  let ρ : Env M 9 := ⟨fun i=>[w,R,f,g,ζ,F,G,B,H].get i,fun _=>w⟩
  obtain ⟨D,dU,law⟩ := plain_jensen_limit_separation Z lim seed.transitive lev rU φ ρ
    (Fin.cases wU (Fin.cases rU (Fin.cases (tr R rU f ((real.2 f).mpr (fn0_function_l K idx.fst)))
      (Fin.cases (tr R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))) (Fin.cases zU
      (Fin.cases fU (Fin.cases gU (Fin.cases bU (Fin.cases hU' (fun i=>i.elim0))))))))))
  have read d : M.mem d D↔M.mem d R∧VpCutUniversal w R f g ζ F G B H d := by
    rw [law]
    simp only [schema_read,φ,vp_cut_universal_read Z]
    rfl
  have dr : M.MemberSubset D R := fun y h=>((read y).mp h).1
  have dG := all D dU dr
  obtain ⟨dQ,j,jz,dj⟩ := (cut D).mp dG
  obtain ⟨i,iz,ji⟩ := zlim.2.2 j jz
  obtain ⟨r,rr,ri⟩ := fo i iz
  obtain ⟨s,sr,p,pB,ps,X,xG,px,xi⟩ := pick i iz
  have rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
  obtain ⟨c,rs⟩ := gh_codePair_exists Z real.1 idx (rf r rr) (rf s sr)
  have cr := (real.2 c).mpr (fn0_function_l K rs.1)
  obtain ⟨map,mc,hit⟩ := gh_pair_map Z real idx cr
  have red : Reduces (M:=M) w R X D := by
    refine ⟨map,mc,?_⟩
    intro t tr d dr td
    have pair := hit t d td
    constructor
    · intro tx
      exact (read d).mpr ⟨dr,t,tr,r,rr,s,sr,c,cr,rs,pair,i,iz,ri,p,pB,ps,X,xG,px,tx⟩
    · intro dd
      obtain ⟨_,t',tr',r',rr',s',sr',c',cr',rs',pair',i',iz',ri',p',pB',ps',X',xG',px',tx'⟩ := (read d).mp dd
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf t tr) (rf c cr) (rf t' tr') (rf c' cr') pair pair'
      obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf r rr) (rf s sr) (rf r' rr') (rf s' sr') rs rs'
      obtain rfl := ff.1.2 _ _ _ ri ri'
      have eq := kpair_unique_l M Z.1 ps ps'
      subst p'
      obtain rfl := Hf.1.2 _ _ _ px px'
      exact tx'
  obtain ⟨xQ,_,_,_⟩ := (cut X).mp xG
  have xir := ((hread X i).mp xi).2
  have strict := (rw.2.2.2.2 D dQ X xQ j (zγ j jz) i (zγ i iz) dj xir).mpr ji
  exact strict.2 red

#print axioms vp_omitted_cut_no_surj
end UltimateL.RouteCol
