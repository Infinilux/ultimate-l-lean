import ColumnZhuPrefixRankQuery
import YesMetaZFC.SetTheory.Collapse.RelationRank
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded
variable {W E : Structure.{0}} (T : W.Models ZF) (ZE : E.Models ZF) (k : FullMap W E)
local_alias "K" => ZF.modelsKP T
local_alias "I" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "J" => kp_pair_l KE
set_option maxHeartbeats 1900000

/-- A full membership map preserves the actual ordinal rank of each
individual ground object, even when it does not preserve ambient powersets
or entire rank levels. Internal foundation in E, not host wellfoundedness. -/
theorem zhu_ground_rank_image {u α : W.Domain} (rk : Rk_d I u α) :
    Rk_d J (k.map u) (k.map α) := by
  obtain ⟨β,su⟩ := KP.exists_successor K α
  obtain ⟨C,rank⟩ := ZF.v_exists_l I T (KP.successor_isOrdinal K (rk.ordinal I) su)
  have uc : W.mem u C := (ZF.rk_mem_l I T rk rank).mpr su.predecessor_mem
  obtain ⟨δ,G,ord,fn,_,read⟩ := ZF.rk_image_l I T (v_transitive_l I rank)
  have fn' := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) k.map k.inj k.full fn
  have gr a r : E.PairMember J (k.map a) (k.map r) (k.map G)↔W.mem a C∧Rk_d I a r := by
    rw [← read a r]
    exact (image_entry_iff_l k.map k.inj k.full (KP.exists_pair K) ZE.1 a r G).symm
  have row x ρ (xr : E.PairMember J x ρ (k.map G)) :
      E.IsOrdinal ρ ∧ ∀b,E.mem b ρ↔∃y s,E.mem y x∧E.PairMember J y s (k.map G)∧(b=s∨E.mem b s) := by
    obtain ⟨a,ac,rfl⟩ := (k.full C x).mp (fn'.input_mem_of_pairMember xr)
    obtain ⟨r,rd,rfl⟩ := (k.full δ ρ).mp (fn'.output_mem_of_pairMember xr)
    have rr := ((gr a r).mp xr).2
    refine ⟨image_ordinal_l k.map k.inj k.full T.1 (fun _=>KP.mem_minimal_exists_d KE) (rr.ordinal I),fun b=>?_⟩
    constructor
    · intro br
      obtain ⟨b₀,b₀r,rfl⟩ := (k.full r b).mp br
      obtain ⟨y,s,ya,rs,bs⟩ := (rk_sup_l I T rr b₀).mp b₀r
      exact ⟨k.map y,k.map s,k.mem.mpr ya,(gr y s).mpr ⟨v_transitive_l I rank a ac y ya,rs⟩,
        bs.elim (fun eq=>.inl (congrArg k.map eq)) (fun h=>.inr (k.mem.mpr h))⟩
    · rintro ⟨y,s,yx,ys,bs⟩
      obtain ⟨y₀,ya,rfl⟩ := (k.full a y).mp yx
      obtain ⟨s₀,_,rfl⟩ := (k.full δ s).mp (fn'.output_mem_of_pairMember ys)
      have rs := ((gr y₀ s₀).mp ys).2
      have small := ZF.rk_member_l I T rs rr ya
      rcases bs with rfl|bs
      · exact k.mem.mpr small
      · exact (image_ordinal_l k.map k.inj k.full T.1 (fun _=>KP.mem_minimal_exists_d KE) (rr.ordinal I)).transitive _ (k.mem.mpr small) _ bs
  let ρ : Env E 1 := ⟨fun _=>k.map G,fun _=>k.map G⟩
  let φ : UnarySchema 1 := {code := closedₛ set[2] ⟪∀ r, ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 2)⌝ₛ,r,⌜(.bound 1 : Term 2)⌝ₛ) → ⌜(rk_m (𝒞:=kpair_convention_l))⌝ₚ(⌜(.newest : Term 2)⌝ₛ,r)⟫}
  have sat t : φ.denote ρ t↔∀r,E.PairMember J t r (k.map G)→Rk_d J t r := by
    simp only [φ,schema_eval,Formula.satisfies_imp_iff,Formula.satisfies_forall_iff,rd_entry0_sat_l ZE.1,rk_sat_l J ZE.1,Definitional.Term.eval_weaken]
    rfl
  have all t : φ.denote ρ t := by
    apply ZF.mem_ind_l E ZE J φ ρ ?_ t
    intro a ih
    apply (sat a).mpr
    intro r ar
    obtain ⟨r',rk'⟩ := ZF.rk_exists_l J ZE a
    have eq : r=r' := ZE.1.eq_of_same_members _ _ fun b=>by
      rw [(row a r ar).2 b,rk_sup_l J ZE rk' b]
      constructor
      · rintro ⟨y,s,ya,ys,bs⟩
        exact ⟨y,s,ya,(sat y).mp (ih y ya) s ys,bs⟩
      · rintro ⟨y,s,ya,rs,bs⟩
        have yc := image_transitive_l k.map k.full (v_transitive_l I rank) a (fn'.input_mem_of_pairMember ar) y ya
        obtain ⟨s',_,ys'⟩ := fn'.2.2 y yc
        have eq := rk_unique_l J ZE.1 rs ((sat y).mp (ih y ya) s' ys')
        exact ⟨y,s',ya,ys',eq ▸ bs⟩
    exact eq.symm ▸ rk'
  exact (sat (k.map u)).mp (all (k.map u)) (k.map α) ((gr u α).mpr ⟨uc,rk⟩)

#print axioms zhu_ground_rank_image
end UltimateL.RouteCol

