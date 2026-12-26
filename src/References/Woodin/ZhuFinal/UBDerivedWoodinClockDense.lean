import UBDerivedWoodinClockTable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2800000

/-- Exact remaining local 5.43 input. For EVERY finite prior stem,
one measure-one next-degree row supplies true local Woodin clocks
above the first-Hartogs cutoff of that next degree. -/
def VpLocalWoodinSupply (w S G _D F U lam : M.Domain) : Prop :=
  ∀ s,M.mem s F→∃ B,M.mem B U∧
    ∀ d,M.mem d B→∀ t,M.mem t F→Fseq_end_d J w t s d→
      ∃ a,M.mem a lam∧VpStemClockGood Z S w G t a

set_predicate VpHighClockTrunk / vpHighClockTrunk_m (H p a) in M :=
  ⟪∃s C k,kpair0_sat_l(p,s,C)∧rd_entry0_sat_l(s,k,H)∧a∈k⟫

include Z in
theorem vp_local_woodin_dense {w R S G B D F U lam H P L a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (degrees : RelDegreeSpace R S D)
    (martin : RelMartin R S D U) (space : Fseq_space_d J w D F)
    (pc : ∀p,M.mem p P↔MathiasCondition Z w F D U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (graph : VpFirstGraph Z S D B G)
    (hf : M.IsSetFunctionFromTo J H F lam)
    (hr : ∀s k,Rd_entry_d s k H↔M.mem s F∧VpStemClockMin Z S w G s lam k)
    (supply : VpLocalWoodinSupply Z w S G D F U lam)
    (ol : M.IsOrdinal lam) (oa : M.IsOrdinal a) (small : M.CardinalLessOrEqual J a w)
    (above : M.MemberSubset w a) :
    ∃ V,Dense_set_d M P L P V∧
      ∀ p,M.mem p V→∃ s C k O,KPair_d M p s C∧Rd_entry_d s k H∧M.mem a k∧KPair_d M O S s∧
        ∃ δ : (hb_model_l Z O).Domain,δ.val=k∧Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z O))) δ := by
  have ult := relative_martin_maximal Z real ad degrees martin
  obtain ⟨c,cr,cone⟩ := vp_counted_ordinal_first_cone Z real graph oa small
  obtainₛ A,ar := ⟪d∈D | ∃h,rd_entry0_sat_l(d,h,G)∧a∈h⟫
  have au : M.mem A U := (martin A).mpr ⟨fun d da=>((ar d).mp da).1,c,cr,
    fun y yr d le deg=>by
      have dd := (degrees d).mpr ⟨y,yr,deg⟩
      obtain ⟨h,_,dh⟩ := graph.1.2.2 d dd
      exact (ar d).mpr ⟨dd,h,dh,cone y yr le d h deg dh⟩⟩
  obtainₛ V,vr := ⟪p∈P | VpHighClockTrunk(H,p,a)⟫
  refine ⟨V,⟨fun p pv=>⟨((vr p).mp pv).1,fun eq=>KP.mem_irrefl_d K P (eq ▸ ((vr p).mp pv).1)⟩,?_⟩,?_⟩
  · intro p pp _
    obtain ⟨s,C,ps,tree⟩ := (pc p).mp pp
    obtain ⟨Y,yu,ys⟩ := tree.2.2.2.2 s tree.2.1 (fun _ h=>h)
    obtain ⟨D₀,du,dl⟩ := supply s tree.1
    obtain ⟨I₀,iu,ia,id⟩ := ult.1.2.2.2 A D₀ au du
    obtain ⟨J₀,ju,ji,jy⟩ := ult.1.2.2.2 I₀ Y iu yu
    obtain ⟨d,dj⟩ := ult.2.1 J₀ ju
    obtain ⟨_,h,dh,ah⟩ := (ar d).mp (ia d (ji d dj))
    obtain ⟨_,t,tc,tf,ve⟩ := (ys d).mp (jy d dj)
    obtain ⟨b,bl,bg⟩ := dl d (id d (ji d dj)) t tf ve
    obtain ⟨k,_,tk⟩ := hf.2.2 t tf
    have kgood : VpStemClockGood Z S w G t k := by
      rcases ((hr t k).mp tk).2 with ⟨_,good,_⟩|⟨_,no⟩
      · exact good
      · exact (no b bl bg).elim
    obtain ⟨O,s',d',h',⟨_,ve',dh',hk⟩,_⟩ := kgood
    obtain ⟨_,eq⟩ := fseq_end_unique_l J Z.1 ve ve'
    subst d'
    obtain rfl := graph.1.1.2 d h h' dh dh'
    have ak : M.mem a k := (ol.mem (hf.output_mem_of_pairMember tk)).transitive h hk a ah
    obtain ⟨C',tree',sub⟩ := mathias_reroot Z real.1 space tree (ve.subset_l J) tc
    obtain ⟨q,qp⟩ := J.total t C'
    have qP := (pc q).mpr ⟨t,C',qp,tree'⟩
    exact ⟨q,⟨qP,fun eq=>KP.mem_irrefl_d K P (eq ▸ qP),
      (order q p).mpr ⟨qP,pp,t,C',s,C,qp,ps,ve.subset_l J,sub⟩⟩,
      (vr q).mpr ⟨qP,t,C',k,qp,tk,ak⟩⟩
  · intro p pv
    obtain ⟨_,s,C,k,ps,sk,ak⟩ := (vr p).mp pv
    rcases ((hr s k).mp sk).2 with ⟨_,good,_⟩|⟨kw,_⟩
    · obtain ⟨O,t,d,h,⟨pair,_,_,_⟩,δ,de,wd⟩ := good
      exact ⟨s,C,k,O,ps,sk,ak,pair,δ,de,wd⟩
    · exact (KP.mem_irrefl_d K a (above a (kw ▸ ak))).elim

#print axioms vp_local_woodin_dense
end UltimateL.HODSeat.RelativeDegree.Vopenka
