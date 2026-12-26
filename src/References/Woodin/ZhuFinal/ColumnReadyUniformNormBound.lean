import ColumnReadyPrefixCommon
import ColumnReadyCutLimitCardinal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2600000

set_predicate VpFamilyRow / vp_family_row_m (Q V c C) in M :=
  ⟪C⊆Q∧∀z∈Q,(z∈C↔rd_entry0_sat_l(c,z,V))⟫
theorem vp_family_row_delta {n} (Q V c C : Term n) : (vp_family_row_m Q V c C).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))

include Z in
theorem vp_family_row_unique {Q V c C D : M.Domain}
    (h : VpFamilyRow Q V c C) (k : VpFamilyRow Q V c D) : C=D := by
  apply Z.1.eq_of_same_members
  intro z
  by_cases zq : M.mem z Q
  · exact (h.2 z zq).trans (k.2 z zq).symm
  · exact iff_of_false (fun zc=>zq (h.1 z zc)) (fun zd=>zq (k.1 z zd))

set_predicate VpFamilyRankRead / vp_family_rank_read_m (w R f g Q V T ζ r i) in M using K,Z.1 :=
  ⟪∃c∈R,∃x∈R,GhCodePair(w,f,g,c,x,r)∧
    ∃C∈T,VpFamilyRow(Q,V,c,C)∧∃a∈ζ,KP.ord0_sat_l(a)∧
    ∃H∈T,VpNormPrefix(R,C,a,H)∧rd_entry0_sat_l(x,i,H)⟫
theorem vp_family_rank_read_delta {n} (w R f g Q V T ζ r i : Term n) :
    (vp_family_rank_read_m w R f g Q V T ζ r i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_ready_pair_delta ..) (.existsMem _
    (.conj (vp_family_row_delta ..) (.existsMem _ (.conj (KP.ord0_delta_l _)
      (.existsMem _ (.conj (vp_norm_prefix_delta ..) (rd_entry0_delta_l ..)))))))))

set_predicate VpFamilyRankMapRow / vp_family_rank_map_row_m (w R f g Q V T ζ o z) in M using K,Z.1 satisfies vp_family_rank_map_read :=
  ⟪∃r∈R,∃i∈ζ,kpair0_sat_l(z,r,i)∧
    (VpFamilyRankRead(w,R,f,g,Q,V,T,ζ,r,i)∨(GhEqual(i,o)∧∀j∈ζ,¬VpFamilyRankRead(w,R,f,g,Q,V,T,ζ,r,j)))⟫
theorem vp_family_rank_map_delta {n} (w R f g Q V T ζ o z : Term n) :
    (vp_family_rank_map_row_m w R f g Q V T ζ o z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.disj (vp_family_rank_read_delta ..)
    (.conj (.atom ..) (.forallMem _ (.neg (vp_family_rank_read_delta ..)))))))

theorem vp_family_rank_unique {w R f g Q V T ζ r i j : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (one : VpFamilyRankRead w R f g Q V T ζ r i) (two : VpFamilyRankRead w R f g Q V T ζ r j) : i=j := by
  obtain ⟨c,cr,x,xr,cx,C,ct,row,a,_,oa,H,ht,pre,xi⟩ := one
  obtain ⟨d,dr,y,yr,dy,C',ct',row',b,_,ob,G,gt,pre',yj⟩ := two
  have rf t (rt : M.mem t R) := fn0_of_function_l K ((real.2 t).mp rt)
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx (rf c cr) (rf x xr) (rf d dr) (rf y yr) cx dy
  obtain rfl := vp_family_row_unique Z row row'
  exact vp_prefix_common_value_unique Z oa ob pre pre' xi yj

set_predicate VpReadySection / vp_ready_section_m (V c z) in M satisfies vp_ready_section_read :=
  ⟪rd_entry0_sat_l(c,z,V)⟫

/-- Strictly below ζ: all genuine ordinal norms whose comparison
occurs as a section of a SINGLE actual family table in U admit
a common bound. Actual complete rank length need not belong to U;
bounded prefixes below ζ suffice. Invalid codes are assigned 0
using consistency of arbitrary genuine prefix certificates. -/
theorem vp_ready_uniform_norm_bound {w R A S U β V ζ Q : M.Domain}
    (real : Baire_d I w R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U) (su : M.mem S U) (ready : GhReadyAt S U su)
    (vU : M.mem V U) (qU : M.mem Q U) (_prod : M.IsCartesianProduct I Q R R)
    (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ) (wζ : M.mem w ζ)
    (no : ¬∃F,M.mem F U∧M.IsSetFunctionFromTo I F R ζ∧M.IsSetSurjectiveOnto I F R ζ) :
    ∃δ,M.mem δ ζ∧∀c C η N,M.mem c R→VpFamilyRow Q V c C→M.IsOrdinal η→
      M.IsSetFunctionFromTo I N R η→M.IsSetSurjectiveOnto I N R η→
      (∀x y i j,Rd_entry_d x i N→Rd_entry_d y j N→(Rd_entry_d x y C↔M.mem i j))→
      M.MemberSubset η δ := by
  have trU := ja_transitive_l S K₁ seed.transitive lev.2
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed trU su ready
  obtain ⟨_,_,wU,_⟩ := gh_rud_closed_real_core Z real rud rU
  have zU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 ζ zβ
  obtain ⟨f,g,idx⟩ := kc_index_exists_l Z real.1
  have fiU := trU R rU f ((real.2 f).mpr (fn0_function_l K idx.fst))
  have giU := trU R rU g ((real.2 g).mpr (fn0_function_l K idx.snd))
  obtain ⟨i,iβ,B,jB,keep⟩ := gh_support_finite Z lim lev [w,R,Q,V,ζ]
    (by simp [wU,rU,qU,vU,zU])
  have trB := ja_transitive_l S K₁ seed.transitive jB.2
  have bU := ja_mem_l S K₁ iβ jB.2 lev.2
  have cross := limit_cross_values_of_native Z lim.1 trU su
    (ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2) ready.2.1
  obtain ⟨T,tU,jT⟩ := cross B bU w (lim.1.transitive ζ zβ w wζ)
  have trT := ja_transitive_l B K₁ trB jT
  let levT : Ja_d B w T := ⟨real.1.isOrdinal K,jT⟩
  have wlim := real.1.isLimitOrdinal K
  have rudT := plain_jensen_limit_rud Z wlim levT
  have kt u (h : u∈[w,R,Q,V,ζ]) : M.mem u T := ja_seed_l B K₁ jT u (keep u h)
  obtain ⟨Tstar,tsU,jstar⟩ := cross T tU ζ zβ
  have tstar x (xt : M.mem x T) : M.mem x Tstar := ja_seed_l T K₁ jstar x xt
  have rows c (cr : M.mem c R) : ∃D,M.mem D T∧VpFamilyRow Q V c D := by
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ vp_ready_section_m (.bound 1) (.bound 2) .newest
      delta0 := deltaₛ rd_entry0_delta_l .. }
    let ρ : Env M 2 := ⟨fun i=>[V,c].get i,fun _=>V⟩
    obtain ⟨D,dt,read⟩ := plain_jensen_limit_separation Z wlim trB levT (kt Q (by simp)) φ ρ
      (Fin.cases (kt V (by simp)) (Fin.cases (trT R (kt R (by simp)) c cr) (fun i=>i.elim0)))
    have sat z : M.mem z D↔M.mem z Q∧Rd_entry_d c z V := by
      rw [read];simp only [schema_read,φ];rw [vp_ready_section_read Z.1];rfl
    exact ⟨D,dt,fun z zd=>((sat z).mp zd).1,fun z zq=>(sat z).trans (and_iff_right zq)⟩
  have readAny c C η N (cr : M.mem c R) (row : VpFamilyRow Q V c C)
      (oe : M.IsOrdinal η) (nf : M.IsSetFunctionFromTo I N R η) (no' : M.IsSetSurjectiveOnto I N R η)
      (cmp : ∀x y i j,Rd_entry_d x i N→Rd_entry_d y j N→(Rd_entry_d x y C↔M.mem i j))
      (j : M.Domain) (jζ : M.mem j ζ) (je : M.mem j η) :
      ∃r,M.mem r R∧VpFamilyRankRead w R f g Q V Tstar ζ r j := by
    obtain ⟨C',ct,row'⟩ := rows c cr
    obtain rfl := vp_family_row_unique Z row row'
    obtain ⟨a,suc⟩ := KP.exists_successor K j
    have aζ := gh_native_jensen_index_below Z zlim jζ suc
    have oa := KP.successor_isOrdinal K (oe.mem je) suc
    have ae : M.MemberSubset a η := fun k h=>(suc k).mp h |>.elim
      (fun kj=>oe.transitive j je k kj) (fun eq=>Z.1.eq_of_same_members k j eq ▸ je)
    have at' := trT ζ (kt ζ (by simp)) a aζ
    obtain ⟨P,pT,prod'⟩ := rudT.exists_l K .prod (kt R (by simp)) at' (kt R (by simp))
    have pp p : M.mem p P↔∃x,M.mem x R∧∃i,M.mem i a∧KPair_d M p x i := by
      refine (prod' p).trans ?_
      exact ⟨fun ⟨x,i,xr,ia,pair⟩=>⟨x,xr,i,ia,pair⟩,fun ⟨x,xr,i,ia,pair⟩=>⟨x,i,xr,ia,pair⟩⟩
    obtain ⟨b,B',H,sa,jB',hB',pref⟩ := vp_prefix_at_stage_below Z trT (kt R (by simp)) ct at' pT pp oe oa ae nf no' cmp
    have bζ := gh_native_jensen_index_below Z zlim aζ sa
    have hstar := ja_mono_l T K₁ (zlim.1.transitive.memberSubset bζ) jB' jstar H hB'
    obtain ⟨x,xr,xj⟩ := no' j je
    have xH := (vp_prefix_exact Z oe ae oa nf no' cmp pref x j).mpr ⟨xj,suc.predecessor_mem⟩
    let rf t (tr : M.mem t R) := fn0_of_function_l K ((real.2 t).mp tr)
    obtain ⟨r,pair⟩ := gh_codePair_exists Z real.1 idx (rf c cr) (rf x xr)
    exact ⟨r,(real.2 r).mpr (fn0_function_l K pair.1),c,cr,x,xr,pair,C,tstar C ct,row,a,aζ,oa,H,hstar,pref,xH⟩
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have oζ := zlim.1.transitive w wζ o ow
  have oU := trU ζ zU o oζ
  obtain ⟨P,pU,prod'⟩ := rud.exists_l K .prod rU zU rU
  let ψ : Delta0UnarySchema 9 := {
    code := closedₛ vp_family_rank_map_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) (.bound 9) .newest
    delta0 := deltaₛ vp_family_rank_map_delta .. }
  let σ : Env M 9 := ⟨fun i=>[w,R,f,g,Q,V,Tstar,ζ,o].get i,fun _=>w⟩
  obtain ⟨L,lU,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev pU ψ σ
    (Fin.cases wU (Fin.cases rU (Fin.cases fiU (Fin.cases giU (Fin.cases qU
      (Fin.cases vU (Fin.cases tsU (Fin.cases zU (Fin.cases oU (fun i=>i.elim0))))))))))
  have sat z : M.mem z L↔M.mem z P∧VpFamilyRankMapRow w R f g Q V Tstar ζ o z := by
    rw [read];simp only [schema_read,ψ];rw [vp_family_rank_map_read] <;> first | rfl | exact Z | exact K | exact Z.1
  have edge r j : Rd_entry_d r j L↔M.mem r R∧M.mem j ζ∧
    (VpFamilyRankRead w R f g Q V Tstar ζ r j∨j=o∧∀i,M.mem i ζ→¬VpFamilyRankRead w R f g Q V Tstar ζ r i) := by
    constructor
    · rintro ⟨z,pair,zL⟩
      obtain ⟨_,r',rr,j',jζ,pair',h⟩ := (sat z).mp zL
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact ⟨rr,jζ,h⟩
    · rintro ⟨rr,jζ,h⟩
      obtain ⟨z,pair⟩ := I.total r j
      exact ⟨z,pair,(sat z).mpr ⟨(prod' z).mpr ⟨r,j,rr,jζ,pair⟩,r,rr,j,jζ,pair,h⟩⟩
  have total r (rr : M.mem r R) : ∃j,M.mem j ζ∧Rd_entry_d r j L := by
    by_cases h : ∃j,M.mem j ζ∧VpFamilyRankRead w R f g Q V Tstar ζ r j
    · obtain ⟨j,jζ,v⟩ := h
      exact ⟨j,jζ,(edge r j).mpr ⟨rr,jζ,.inl v⟩⟩
    · exact ⟨o,oζ,(edge r o).mpr ⟨rr,oζ,.inr ⟨rfl,fun b bζ h'=>h ⟨b,bζ,h'⟩⟩⟩⟩
  have single r i j (ri : Rd_entry_d r i L) (rj : Rd_entry_d r j L) : i=j := by
    obtain ⟨_,iζ,u⟩ := (edge r i).mp ri
    obtain ⟨_,jζ,v⟩ := (edge r j).mp rj
    rcases u with u|⟨rfl,u⟩
    · rcases v with v|⟨rfl,v⟩
      · exact vp_family_rank_unique Z real idx u v
      · exact (v i iζ u).elim
    · rcases v with v|⟨rfl,_⟩
      · exact (u j jζ v).elim
      · rfl
  have lf : M.IsSetFunctionFromTo I L R ζ := by
    refine ⟨⟨?_,single⟩,?_,total⟩
    · intro z zl
      obtain ⟨_,r,_,i,_,pair,_⟩ := (sat z).mp zl
      exact ⟨r,i,pair⟩
    · intro r
      exact ⟨fun rr=>by obtain ⟨i,_,ri⟩ := total r rr;exact ⟨i,ri⟩,fun ⟨i,ri⟩=>((edge r i).mp ri).1⟩
  obtain ⟨δ,δζ,miss⟩ : ∃δ,M.mem δ ζ∧¬∃r,M.mem r R∧Rd_entry_d r δ L := by
    apply Classical.byContradiction
    intro h
    apply no
    exact ⟨L,lU,lf,fun j jζ=>Classical.byContradiction (fun hm=>h ⟨j,jζ,hm⟩)⟩
  refine ⟨δ,δζ,fun c C η N cr row oe nf no' cmp=>?_⟩
  have nδ : ¬ M.mem δ η := by
    intro de
    obtain ⟨r,rr,rv⟩ := readAny c C η N cr row oe nf no' cmp δ δζ de
    exact miss ⟨r,rr,(edge r δ).mpr ⟨rr,δζ,.inl rv⟩⟩
  rcases KP.ordinal_trichotomy_l K oe (zlim.1.mem δζ) with rfl|ηδ|δη
  · exact fun _=>id
  · exact (zlim.1.mem δζ).transitive.memberSubset ηδ
  · exact (nδ δη).elim

#print axioms vp_family_rank_unique
#print axioms vp_ready_uniform_norm_bound
end UltimateL.RouteCol

