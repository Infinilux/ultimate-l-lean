import UltimateL_Woodin44MSNativeDominance
import UltimateL_Woodin44MSExactSourceBranch

/-! From original-model cone inclusion in both directions to literal
finite-prefix equality of the actual ambient MS leftmost branches.
The original-model table itself is produced in the theorem. This is
a genuine sufficient incidence read, not an exact all-pairs Q. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro.RankMarker
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (u : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem actual_ms_native_prefix_equality {w R : N.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (u.map w) (u.map R))
    {P Q T Pool L e θ C J' Λ Y H S : M.Domain}
    (words : Fseq_space_d J (u.map w) Pool L)
    (number : M.IsSetInjectionFromTo J e L (u.map w))
    (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J')
    (ord : M.IsOrdinal Λ) (pair : M.IsCartesianProduct J Y (u.map w) Λ)
    (space : Fseq_space_d J (u.map w) Y H)
    (nodes : ∀ k, M.mem k S ↔ M.mem k H ∧ Rq_complement_node_d (u.map w) P Q T Pool e θ J' Λ k) :
    ∃ D B A : N.Domain, Fseq_space_d I w w D ∧
      ∀ x y n : N.Domain, N.mem x R → N.mem y R → N.mem n w →
        ∀ p q s t,
          GhChartLeftmost Z (u.map w) Y H S (u.map x) p →
          GhChartLeftmost Z (u.map w) Y H S (u.map y) q →
          M.IsRestrictionOf J s p (u.map n) → M.IsRestrictionOf J t q (u.map n) →
          SectionDigitsAgree w n x y →
          (∀ i, N.mem i n → NativeConeLe w D B A i x y ∧ NativeConeLe w D B A i y x) → s=t := by
  obtain ⟨D,B,A,ds,dom⟩ := actual_ms_native_dominance_table Z W u real upper words number charts ord
  refine ⟨D,B,A,ds,?_⟩
  intro x y n xr yr nw p q s t px qy sp tq same cones
  obtain ⟨f,fx,pzip,fmin⟩ := actual_ms_leftmost_coordinates Z upper.1 ord pair space nodes charts px
  obtain ⟨g,gy,qzip,gmin⟩ := actual_ms_leftmost_coordinates Z upper.1 ord pair space nodes charts qy
  have sub := (upper.1.isOrdinal K).transitive.memberSubset (u.mem.mpr nw)
  have sf := fn0_of_function_l K (sp.isSetFunctionFromTo px.1.1 sub)
  have tf := fn0_of_function_l K (tq.isSetFunctionFromTo qy.1.1 sub)
  let rd := image_entry_iff_l u.map u.inj u.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  apply sf.ext_l Z.1 tf
  intro i ii
  obtain ⟨i₀,iN,rfl⟩ := (u.full n i).mp ii
  have iw := (real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i₀ iN
  obtain ⟨l,_,il⟩ := sf.2.1 (u.map i₀) ii
  obtain ⟨l',_,il'⟩ := tf.2.1 (u.map i₀) ii
  obtain ⟨d,a,id,ia,la⟩ := (pzip (u.map i₀) l).mp ((sp.2 _ _).mp il).2
  obtain ⟨d',b,id',ib,lb⟩ := (qzip (u.map i₀) l').mp ((tq.2 _ _).mp il').2
  have eq := (dom x y i₀ xr yr f g a b fx gy ia ib (fmin _ _ ia) (gmin _ _ ib)).2
    (cones i₀ iN).1 (cones i₀ iN).2
  have xfn := (real.2 x).mp xr
  obtain ⟨j,v,jv,ij,rfl⟩ := (image_entries_l u.map u.full xfn.1.1 (u.map i₀) d).mp id
  have eq' := u.inj ij
  subst j
  have iy := (rd i₀ v y).mp (same i₀ iN v (xfn.output_mem_of_pairMember jv) jv)
  have digit := qy.1.2.2.1.1.2 _ _ _ iy id'
  have ll := J.unique la (by rw [digit,eq]; exact lb)
  exact ⟨l,il,ll.symm ▸ il'⟩

#print axioms actual_ms_native_prefix_equality
end UltimateL.Woodin44.MSCandidate
