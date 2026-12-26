import ColumnReadyAllOrdinalRelations
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2200000

set_predicate VpReadyCompose / vp_ready_compose_m (R D A F H z) in M satisfies vp_ready_compose_read :=
  ⟪∃r∈R,∃a∈A,kpair0_sat_l(z,r,a)∧∃i∈D,rd_entry0_sat_l(r,i,F)∧rd_entry0_sat_l(i,a,H)⟫

theorem vp_ready_compose_delta {n} (R D A F H z : Term n) :
    (vp_ready_compose_m R D A F H z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

/-- Rud composition with an exact ambient graph, independently of
any collection hypothesis for the Ready carrier. -/
theorem vp_ready_compose {S U β R D A F H : M.Domain}
    (trS : M.TransitiveSet S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (rU : M.mem R U) (dU : M.mem D U) (aU : M.mem A U)
    (fU : M.mem F U) (hU : M.mem H U)
    (ff : M.IsSetFunctionFromTo I F R D) (hf : M.IsSetFunctionFromTo I H D A) :
    ∃G,M.mem G U∧M.IsSetFunctionFromTo I G R A∧
      (∀r a,Rd_entry_d r a G↔M.mem r R∧∃i,Rd_entry_d r i F∧Rd_entry_d i a H) := by
  obtain ⟨G,gf,gr⟩ := ZF.exists_compositionFunction Z I ff hf
  have rud := plain_jensen_limit_rud Z lim lev
  obtain ⟨Q,qU,prod⟩ := rud.exists_l K .prod rU aU rU
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ vp_ready_compose_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ vp_ready_compose_delta .. }
  let ρ : Env M 5 := ⟨fun i=>[R,D,A,F,H].get i,fun _=>R⟩
  obtain ⟨G',g'U,law⟩ := plain_jensen_limit_separation Z lim trS lev qU φ ρ
    (Fin.cases rU (Fin.cases dU (Fin.cases aU (Fin.cases fU (Fin.cases hU (fun i=>i.elim0))))))
  have sat z : M.mem z G'↔M.mem z Q∧VpReadyCompose R D A F H z := by
    rw [law];simp only [schema_read,φ];rw [vp_ready_compose_read Z.1];rfl
  have eq : G'=G := Z.1.eq_of_same_members _ _ fun z=>by
    constructor
    · intro zg
      obtain ⟨_,r,rr,a,_,pair,i,_,ri,ia⟩ := (sat z).mp zg
      obtain ⟨z',pair',zg'⟩ := (gr r a).mpr ⟨rr,i,ri,ia⟩
      exact (kpair_unique_l M Z.1 pair pair').symm ▸ zg'
    · intro zg
      obtain ⟨r,a,pair⟩ := gf.1.1 z zg
      obtain ⟨rr,i,ri,ia⟩ := (gr r a).mp ⟨z,pair,zg⟩
      have aa := hf.output_mem_of_pairMember ia
      exact (sat z).mpr ⟨(prod z).mpr ⟨r,a,rr,aa,pair⟩,r,rr,a,aa,pair,i,ff.output_mem_of_pairMember ri,ri,ia⟩
  exact ⟨G,eq ▸ g'U,gf,gr⟩

/-- A surjection onto a smaller ordinal already in the level can
be transported along any actual ordinal bijection of that ordinal
with another ordinal below the actual Jensen height. Thus the
internal missing surjection cutoff must be an ambient cardinal. -/
theorem vp_ready_surj_by_equinumerous {w R A S U β κ ζ F : M.Domain}
    (real : Baire_d I w R) (ad : AD_d I)
    (seed : Seed (M:=M) A R S) (lim : M.IsLimitOrdinal β) (lev : Ja_d S β U)
    (su : M.mem S U) (ready : GhReadyAt S U su)
    (kβ : M.mem κ β) (zβ : M.mem ζ β)
    (fU : M.mem F U) (ff : M.IsSetFunctionFromTo I F R κ) (fo : M.IsSetSurjectiveOnto I F R κ)
    (eq : M.Equinumerous I κ ζ) :
    ∃G,M.mem G U∧M.IsSetFunctionFromTo I G R ζ∧M.IsSetSurjectiveOnto I G R ζ := by
  obtain ⟨H,⟨hf,_hi⟩,ho⟩ := eq
  have ord := lim.1.mem kβ
  have kU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 κ kβ
  have zU := ja_ordinal_subset_l K₁ seed.transitive lev.1 lev.2 ζ zβ
  obtainₛ C,_cr,read := ⟪i,j∈κ|∃a∈ζ,∃b∈ζ,rd_entry0_sat_l(i,a,H)∧rd_entry0_sat_l(j,b,H)∧a∈b⟫ using I
  have csub p (pc : M.mem p C) : ∃i j,M.mem i κ∧M.mem j κ∧KPair_d M p i j := by
    obtain ⟨i,j,pair⟩ := _cr.1 p pc
    obtain ⟨ik,jk,_⟩ := (read i j).mp ⟨p,pair,pc⟩
    exact ⟨i,j,ik,jk,pair⟩
  have cU := vp_ready_all_ordinal_relations Z real ad seed lim lev su ready kU fU ord ff fo csub
  have cmp i j a b (ia : Rd_entry_d i a H) (jb : Rd_entry_d j b H) :
      Rd_entry_d i j C↔M.mem a b := by
    constructor
    · intro ij
      obtain ⟨_,_,a',_,b',_,ia',jb',ab⟩ := (read i j).mp ij
      exact (hf.1.2 _ _ _ ia' ia) ▸ (hf.1.2 _ _ _ jb' jb) ▸ ab
    · intro ab
      exact (read i j).mpr ⟨hf.input_mem_of_pairMember ia,hf.input_mem_of_pairMember jb,
        a,hf.output_mem_of_pairMember ia,b,hf.output_mem_of_pairMember jb,ia,jb,ab⟩
  have hU := vp_norm_map_in_ready Z seed.transitive lim lev su ready kU cU zβ hf ho cmp
  obtain ⟨rU,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed (ja_transitive_l S K₁ seed.transitive lev.2) su ready
  obtain ⟨G,gU,gf,gr⟩ := vp_ready_compose Z seed.transitive lim lev rU kU zU fU hU ff hf
  exact ⟨G,gU,gf,fun a az=>by
    obtain ⟨i,ik,ia⟩ := ho a az
    obtain ⟨r,rr,ri⟩ := fo i ik
    exact ⟨r,rr,(gr r a).mpr ⟨rr,i,ri,ia⟩⟩⟩

#print axioms vp_ready_compose
#print axioms vp_ready_surj_by_equinumerous
end UltimateL.RouteCol

