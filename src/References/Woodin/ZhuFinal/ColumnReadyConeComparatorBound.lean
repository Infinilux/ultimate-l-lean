import ColumnReadyConeComparatorExact
import ColumnReadyUniformNormBound
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1600000

set_predicate VpConeCompareRow / vp_cone_compare_row_m (R A B L o z) in M satisfies vp_cone_compare_row_read :=
  ⟪∃p∈R,∃q∈R,kpair0_sat_l(z,p,q)∧VpConeCompare(R,A,B,L,o,p,q)⟫
theorem vp_cone_compare_row_delta {n} (R A B L o z : Term n) :
    (vp_cone_compare_row_m R A B L o z).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (vp_cone_compare_delta ..)))

/-- The true quotient rank is strictly below the original omitted cut ζ
as soon as its cone read tables have been constructed in U.
Neither the huge section set nor the ultrafilter belongs to U by
premise: only their ordinal-valued local read and real relation do. -/
theorem vp_ready_cone_quotient_bound {w R A₀ S₀ U₀ β ζ S A B L o D U F X δ Kmap : M.Domain}
    (real : Baire_d I w R) (seed : Seed (M:=M) A₀ R S₀)
    (lim : M.IsLimitOrdinal β) (lev : Ja_d S₀ β U₀)
    (su : M.mem S₀ U₀) (ready : GhReadyAt S₀ U₀ su)
    (zβ : M.mem ζ β) (zlim : M.IsLimitOrdinal ζ) (wζ : M.mem w ζ)
    (no : ¬∃N,M.mem N U₀∧M.IsSetFunctionFromTo I N R ζ∧M.IsSetSurjectiveOnto I N R ζ)
    (au : M.mem A U₀) (bu : M.mem B U₀) (lu : M.mem L U₀) (ob : M.mem o B)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (le : ∀x y,M.mem x R→M.mem y R→(Rd_entry_d x y A↔RelLe S x y))
    (secs : RelSectionSet D F B X)
    (zero : ∀d a,Rd_entry_d d a F→M.mem o a)
    (typed : ∀p x d v a,M.mem p R→M.mem x R→M.mem v B→RelDegree R S x d→VpConeRaw L p x v→
      Rd_entry_d d a F→M.mem v a)
    (unique : ∀p x v t,M.mem p R→M.mem x R→M.mem v B→M.mem t B→
      VpConeRaw L p x v→VpConeRaw L p x t→v=t)
    (cover : ∀g,M.mem g X→∃p,M.mem p R∧VpConeRep R S A B L o p g)
    (ord : M.IsOrdinal δ)
    (kf : M.IsSetFunctionFromTo I Kmap X δ) (ko : M.IsSetSurjectiveOnto I Kmap X δ)
    (rank : ∀g h i j,Rd_entry_d g i Kmap→Rd_entry_d h j Kmap→(RelLt U g h↔M.mem i j)) :
    M.mem δ ζ := by
  obtain ⟨N,nf,onto,exactRank⟩ :=
    vp_cone_norm_exists Z real space law le secs ob zero typed unique cover ord kf ko rank
  have tr := ja_transitive_l S₀ K₁ seed.transitive lev.2
  obtain ⟨ru,_,_,_,_⟩ := gh_basis_in_actual_ready Z real seed tr su ready
  have rud := plain_jensen_limit_rud Z lim lev
  have ou := tr B bu o ob
  obtain ⟨Q,qu,prod⟩ := rud.exists_l K .prod ru ru ru
  have prod' : M.IsCartesianProduct I Q R R := fun z=>(prod z).trans
    ⟨fun ⟨p,q,pr,qr,pair⟩=>⟨p,pr,q,qr,pair⟩,
      fun ⟨p,pr,q,qr,pair⟩=>⟨p,q,pr,qr,pair⟩⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ vp_cone_compare_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ vp_cone_compare_row_delta .. }
  let ρ : Env M 5 := ⟨fun i=>[R,A,B,L,o].get i,fun _=>B⟩
  obtain ⟨C,cu,read⟩ := plain_jensen_limit_separation Z lim seed.transitive lev qu φ ρ
    (Fin.cases ru (Fin.cases au (Fin.cases bu (Fin.cases lu (Fin.cases ou (fun i=>i.elim0))))))
  have row z : M.mem z C↔M.mem z Q∧VpConeCompareRow R A B L o z := by
    rw [read];simp only [schema_read,φ];rw [vp_cone_compare_row_read Z.1];rfl
  have cmp p q i j (pi : Rd_entry_d p i N) (qj : Rd_entry_d q j N) :
      Rd_entry_d p q C↔M.mem i j := by
    have pr := nf.input_mem_of_pairMember pi
    have qr := nf.input_mem_of_pairMember qj
    constructor
    · rintro ⟨z,pair,zc⟩
      obtain ⟨_,p',_,q',_,pair',h⟩ := (row z).mp zc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact (exactRank p q i j pi qj).mp h
    · intro ij
      obtain ⟨z,pair⟩ := I.total p q
      exact ⟨z,pair,(row z).mpr ⟨(prod z).mpr ⟨p,q,pr,qr,pair⟩,p,pr,q,qr,pair,
        (exactRank p q i j pi qj).mpr ij⟩⟩
  obtain ⟨V,vu,vprod⟩ := rud.exists_l K .prod ru cu ru
  obtain ⟨a,b,_,_,tags⟩ := gh_tags Z real
  have family : VpFamilyRow Q V a C := by
    refine ⟨fun p pc=>((row p).mp pc).1,?_⟩
    intro p pq
    constructor
    · intro pc
      obtain ⟨z,pair⟩ := I.total a p
      exact ⟨z,pair,(vprod z).mpr ⟨a,p,tags.ar,pc,pair⟩⟩
    · rintro ⟨z,pair,zv⟩
      obtain ⟨a',p',_,pc,pair'⟩ := (vprod z).mp zv
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
      exact pc
  obtain ⟨δ',lt,bound⟩ := vp_ready_uniform_norm_bound Z real seed lim lev su ready vu qu prod' zβ zlim wζ no
  have sub := bound a C δ N tags.ar family ord nf onto cmp
  rcases KP.ordinal_trichotomy_l K ord (zlim.1.mem lt) with eq|dlt|ltd
  · exact eq.symm ▸ lt
  · exact zlim.1.transitive δ' lt δ dlt
  · exact (KP.mem_irrefl_d K δ' (sub δ' ltd)).elim

#print axioms vp_ready_cone_quotient_bound
end UltimateL.RouteCol

