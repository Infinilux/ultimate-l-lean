import UltimateL_Woodin44MSNativeLowRead

/-! The first original-model comparison table for the actual high
MS source that decides every case with at least one countable side,
including nonfinite ranks and coanalytic wellfounded candidate cones. -/
namespace UltimateL.Woodin44.MSCandidate
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (u : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate MSNativeLowLE / msNativeLowLE_m (w D B V S x y i) in N using W,I :=
  ⟪∃ r, MSNativeLow(w,D,B,V,S,x,i,r) ∧
    ∀ t, MSNativeLow(w,D,B,V,S,y,i,t) → (r=t ∨ r ∈ t)⟫

/-- For the actual finite-word numbering, pool and complement budget,
construct ONE original set of (i,(x,y)) triples, independently of
both positive inputs. It reads exactly: the actual minimum for x is
countable AND is at most the actual minimum for y. -/
theorem ms_original_countable_comparison_table {w R : N.Domain}
    {P Q T Pool L e κ θ C J₀ Λ : M.Domain}
    (real : Baire_d I w R) (upper : Baire_d J (u.map w) (u.map R))
    (oΛ : M.IsOrdinal Λ) (wκ : M.mem (u.map w) κ)
    (pool : Rq_complete_pool_d (u.map w) P κ Pool)
    (budget : Rq_complement_budget_d Z (u.map w) P Pool κ θ Λ J₀)
    (charts : Rq_pool_quotients_d Z (u.map w) P θ Pool C J₀)
    (words : Fseq_space_d J (u.map w) Pool L) (num : M.IsSetInjectionFromTo J e L (u.map w)) :
    ∃ O : N.Domain, ∀ i x y z a b, N.mem i w → N.mem x R → N.mem y R → KPair_d N z x y →
      MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a →
      MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map y) (u.map i) b →
      (Rd_entry_d i z O ↔ M.CardinalLessOrEqual J a (u.map w) ∧ (a=b ∨ M.mem a b)) := by
  obtain ⟨D,B,V,S,read⟩ := ms_joint_active_edges_original W Z u (P:=P) (Q:=Q) (T:=T) real upper words num
  obtainₛ X,prod := ⟪R × R⟫ using I
  obtainₛ X',prod' := ⟪w × X⟫ using I
  obtainₛ O,entry := ⟪p ∈ X' | ∃ i ∈ w, ∃ z ∈ X,
    kpair0_sat_l(p,i,z) ∧ ∃ x ∈ R, ∃ y ∈ R, kpair0_sat_l(z,x,y) ∧ MSNativeLowLE(w,D,B,V,S,x,y,i)⟫
  have wθ := budget.cardinal.1.transitive κ budget.above (u.map w) wκ
  have cc := pool.countably_complete_l wκ
  have truth {x i r a} (xr : N.mem x R) (low : MSNativeLow W w D B V S x i r)
      (m : MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a) :=
    ms_native_low_correct W Z u real upper.1 budget.cardinal wθ oΛ cc charts
      (fun i j iw jw => read x i j xr iw jw) low m
  have existsLow {x i a} (xr : N.mem x R)
      (m : MSMinimumAt (u.map w) P Q T Pool e θ J₀ Λ (u.map x) (u.map i) a)
      (small : M.CardinalLessOrEqual J a (u.map w)) :=
    ms_native_low_complete W Z u real upper budget.cardinal wθ oΛ cc charts
      (fun i j iw jw => read x i j xr iw jw) m small
  refine ⟨O,?_⟩
  intro i x y z a b iw xr yr zxy ma mb
  have out : Rd_entry_d i z O ↔ MSNativeLowLE W w D B V S x y i := by
    constructor
    · rintro ⟨p,piz,pO⟩
      obtain ⟨_,j,_,z',_,pjz,x',_,y',_,zxy',h⟩ := (entry p).mp pO
      obtain ⟨rfl,rfl⟩ := I.injective piz pjz
      obtain ⟨rfl,rfl⟩ := I.injective zxy zxy'
      exact h
    · intro h
      obtain ⟨p,piz⟩ := I.total i z
      have zX := (prod z).mpr ⟨x,xr,y,yr,zxy⟩
      exact ⟨p,piz,(entry p).mpr ⟨(prod' p).mpr ⟨i,iw,z,zX,piz⟩,i,iw,z,zX,piz,x,xr,y,yr,zxy,h⟩⟩
  rw [out]
  constructor
  · rintro ⟨r,lr,all⟩
    obtain ⟨ra,k,ki⟩ := truth xr lr ma
    have small : M.CardinalLessOrEqual J a (u.map w) := ra ▸ ⟨u.map k,image_injection_l u.map u.inj u.full ki⟩
    obtain ⟨f,sf,ia⟩ := ma.1
    obtain ⟨g,sg,ib⟩ := mb.1
    have oa := oΛ.mem (sf.1.bound_l ia).2
    have ob := oΛ.mem (sg.1.bound_l ib).2
    refine ⟨small,?_⟩
    rcases KP.ordinal_trichotomy_l K oa ob with eq|lt|gt
    · exact .inl eq
    · exact .inr lt
    · obtain ⟨s,ls,sb⟩ := existsLow yr mb (ms_countable_subset Z (oa.transitive.memberSubset gt) small)
      rcases all s ls with rs|rs
      · exact .inl (ra.symm.trans ((congrArg u.map (W.1.eq_of_same_members r s rs)).trans sb))
      · exact .inr (ra ▸ sb ▸ u.mem.mpr rs)
  · rintro ⟨small,ab⟩
    obtain ⟨r,lr,ra⟩ := existsLow xr ma small
    refine ⟨r,lr,?_⟩
    intro s ls
    have sb := (truth yr ls mb).1
    rcases ab with ab | ab
    · have rs : r = s := u.inj (ra.trans (ab.trans sb.symm))
      exact .inl (rs ▸ fun _ => Iff.rfl)
    · exact .inr (u.mem.mp (ra.symm ▸ sb.symm ▸ ab))

#print axioms ms_original_countable_comparison_table
end UltimateL.Woodin44.MSCandidate
