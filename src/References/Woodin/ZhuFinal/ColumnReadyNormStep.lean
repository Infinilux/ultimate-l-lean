import ColumnReadyNormPrefix
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1400000

theorem vp_norm_prefix_delta {n} (R C a H : Term n) : (vp_norm_prefix_m R C a H).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
      (.conj (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
        (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.iff (rd_entry0_delta_l ..) (.mem _ _))))))))
        (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
          (.imp (.neg (rd_entry0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..)))))))))

theorem vp_prefix_of_read {R C α f a H : M.Domain}
    (oa : M.IsOrdinal α) (sub : M.MemberSubset a α)
    (isao : M.IsOrdinal a) (fn : M.IsSetFunctionFromTo I f R α)
    (onto : M.IsSetSurjectiveOnto I f R α)
    (compare : ∀ x y i j,Rd_entry_d x i f→ Rd_entry_d y j f→ (Rd_entry_d x y C ↔ M.mem i j))
    (typed : ∀p,M.mem p H→∃x,M.mem x R∧∃i,M.mem i a∧KPair_d M p x i)
    (read : ∀x i,Rd_entry_d x i H ↔ Rd_entry_d x i f ∧ M.mem i a) :
    VpNormPrefix R C a H := by
  refine ⟨typed,?_,?_,?_⟩
  · intro i ia
    obtain ⟨x,xr,xi⟩ := onto i (sub i ia)
    exact ⟨x,xr,(read x i).mpr ⟨xi,ia⟩⟩
  · intro x xr y yr i ia j ja xi yj
    exact compare x y i j ((read x i).mp xi).1 ((read y j).mp yj).1
  · intro x xr y yr j ja yj nyx
    obtain ⟨i,iα,xi⟩ := fn.2.2 x xr
    have nji := fun (m : M.mem j i) => nyx ((compare y x j i ((read y j).mp yj).1 xi).mpr m)
    have ia : M.mem i a := by
      rcases KP.ordinal_trichotomy_l K (oa.mem iα) (oa.mem (sub j ja)) with rfl|ij|ji
      · exact ja
      · exact isao.transitive j ja i ij
      · exact False.elim (nji ji)
    exact ⟨i,ia,(read x i).mpr ⟨xi,ia⟩⟩

set_predicate VpNormNext / vp_norm_next_m (R C j H x) in M using Z.1 :=
  ⟪ VpNormPrefix(R,C,j,H) ∧ (∀i∈j,¬rd_entry0_sat_l(x,i,H)) ∧
    (∀y∈R, rd_entry0_sat_l(y,x,C) → ∃i∈j,rd_entry0_sat_l(y,i,H)) ⟫

theorem vp_norm_next_delta {n} (R C j H x : Term n) : (vp_norm_next_m R C j H x).IsDelta0 :=
  .conj (vp_norm_prefix_delta ..) (.conj (.forallMem _ (.neg (rd_entry0_delta_l ..)))
    (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))

theorem vp_norm_next_iff {R C α f j H x : M.Domain}
    (oa : M.IsOrdinal α) (jα : M.mem j α)
    (fn : M.IsSetFunctionFromTo I f R α) (onto : M.IsSetSurjectiveOnto I f R α)
    (compare : ∀ x y i j,Rd_entry_d x i f→ Rd_entry_d y j f→ (Rd_entry_d x y C ↔ M.mem i j))
    (xr : M.mem x R) (pref : VpNormPrefix R C j H) :
    VpNormNext R C j H x ↔ Rd_entry_d x j f := by
  have eq := vp_prefix_exact Z oa (oa.transitive j jα) (oa.mem jα) fn onto compare pref
  constructor
  · rintro ⟨_,notin,all⟩
    obtain ⟨b,bα,xb⟩ := fn.2.2 x xr
    rcases KP.ordinal_trichotomy_l K (oa.mem bα) (oa.mem jα) with rfl|bj|jb
    · exact xb
    · exact False.elim (notin b bj ((eq x b).mpr ⟨xb,bj⟩))
    · obtain ⟨y,yr,yj⟩ := onto j jα
      obtain ⟨i,ij,yi⟩ := all y yr ((compare y x j b yj xb).mpr jb)
      have eq' := fn.1.2 _ _ _ ((eq y i).mp yi).1 yj
      exact False.elim (KP.mem_irrefl_d K j (eq' ▸ ij))
  · intro xj
    refine ⟨pref,?_,?_⟩
    · intro i ij xi
      have e := fn.1.2 _ _ _ ((eq x i).mp xi).1 xj
      exact KP.mem_irrefl_d K j (e ▸ ij)
    · intro y yr yx
      obtain ⟨i,_,yi⟩ := fn.2.2 y yr
      have ij := (compare y x i j yi xj).mp yx
      exact ⟨i,ij,(eq y i).mpr ⟨yi,ij⟩⟩

#print axioms vp_prefix_of_read
#print axioms vp_norm_next_iff
end UltimateL.RouteCol
