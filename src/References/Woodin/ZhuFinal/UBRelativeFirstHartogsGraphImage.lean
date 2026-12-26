import UBRelativeFirstHartogsRankStable
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame UltimateL.HODSeat.RelativeDegree
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 6000000

/-- Literal relative universes based on the same seed are isomorphic:
the all-ordinal map aligns every Jensen stage. -/
theorem vp_relative_full_surjective {T:N.Domain} (tr:N.TransitiveSet T)
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a) :
    ∃ j:FullMap (relativeModel W T) (relativeModel Z (e.map T)),
        Function.Surjective j.map ∧ ∀ a,(j.map a).val=e.map a.val := by
  let φ : (relativeModel W T).Domain→(relativeModel Z (e.map T)).Domain :=
    fun a=>⟨e.map a.val,(vp_la_image_iff Z W e ords).mp a.property⟩
  have inj : Function.Injective φ := fun a b eq=>Subtype.ext (e.inj (congrArg Subtype.val eq))
  have full a b : (relativeModel Z (e.map T)).mem b (φ a) ↔
    ∃ c,(relativeModel W T).mem c a∧φ c=b := by
    constructor
    · intro ba
      obtain ⟨c,ca,eq⟩ := (e.full a.val b.val).mp ba
      let v:(relativeModel W T).Domain := ⟨c,la_transitive_l T (ZF.models_kpi_l W) tr a.property ca⟩
      exact ⟨v,ca,Subtype.ext eq⟩
    · rintro ⟨c,ca,eq⟩
      subst b
      exact e.mem.mpr ca
  refine ⟨⟨φ,inj,full⟩,?_,fun _=>rfl⟩
  intro b
  obtain ⟨a,eq⟩ := la_full_image_contains W Z e ords b.property
  exact ⟨⟨a,(vp_la_image_iff Z W e ords).mpr (eq.symm ▸ b.property)⟩,Subtype.ext eq⟩

theorem vp_first_hartogs_surj_image {A B:Structure.{0}} (ZA:A.Models ZF) (ZB:B.Models ZF)
    (j:FullMap A B) (onto:Function.Surjective j.map) {d h:A.Domain}
    (cut:VpFirstHartogs ZA d h) :
    VpFirstHartogs ZB (j.map d) (j.map h) := by
  obtain ⟨_,w,hw,hh⟩ := cut
  have KB:=ZF.modelsKP ZB
  have KA:=ZF.modelsKP ZA
  have oh := image_ordinal_l j.map j.inj j.full ZA.1 (fun _=>KP.mem_minimal_exists_d KB) hh.1
  refine ⟨fun _=>Iff.rfl,j.map w,image_omega_kp_l j.map j.inj j.full ZA KB hw,oh,?_⟩
  intro b ob
  obtain ⟨a,rfl⟩ := onto b
  have oa := image_ordinal_reflect_l j.map j.inj j.full ZB.1 ob
  refine ⟨?_,?_⟩
  · intro ah
    obtain ⟨i,ii⟩ := (hh.2 a oa).mp (j.mem.mp ah)
    exact ⟨j.map i,image_injection_l (hEN:=ZB.1) (hPN:=KP.exists_pair KB) j.map j.inj j.full ii⟩
  · rintro ⟨f,ff⟩
    obtain ⟨f0,rfl⟩ := onto f
    have fi : A.IsSetInjectionFromTo (kp_pair_l KA) f0 a w := by
      refine ⟨function_down ZB ZA j ff.1,?_⟩
      intro x y k xk yk
      exact j.inj (ff.2 _ _ _
        ((image_entry_iff_l j.map j.inj j.full (KP.exists_pair KA) ZB.1 _ _ _).mp xk)
        ((image_entry_iff_l j.map j.inj j.full (KP.exists_pair KA) ZB.1 _ _ _).mp yk))
    exact j.mem.mpr ((hh.2 a oa).mpr ⟨f0,fi⟩)

theorem vp_first_graph_image {S D F B:N.Domain}
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a) (graph:VpFirstGraph W S D B F) :
    VpFirstGraph Z (e.map S) (e.map D) (e.map B) (e.map F) := by
  refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full graph.1,?_⟩
  intro d a da T seed
  obtain ⟨d0,a0,da0,rfl,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full da
  obtain ⟨T0,s0⟩ := seed_exists W S d0
  have s' := vp_seed_image Z W e s0
  obtain rfl := seed.unique Z s'
  obtain ⟨h,ha,hcut⟩ := graph.2 d0 a0 da0 T0 s0
  obtain ⟨j,onto,read⟩ := vp_relative_full_surjective Z W e s0.transitive ords
  have top := vp_first_hartogs_surj_image (la_model_zf_l T0 W s0.transitive)
    (la_model_zf_l (e.map T0) Z s'.transitive) j onto hcut
  have de : j.map ⟨d0,s0.contains_right W⟩ =
    (⟨e.map d0,s'.contains_right Z⟩:(relativeModel Z (e.map T0)).Domain) := Subtype.ext (read _)
  exact ⟨j.map h,(read h).trans (congrArg e.map ha),de ▸ top⟩

#print axioms vp_relative_full_surjective
#print axioms vp_first_graph_image
end UltimateL.HODSeat.RelativeDegree.Vopenka
