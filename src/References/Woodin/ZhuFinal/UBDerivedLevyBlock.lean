import UBDerivedInverseL
import YesMetaZFC.SetTheory.Pmax.Prep.MAIterand
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing YesMetaZFC.SetTheory.Pmax.Prep
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W : Structure.{0}} (Z : W.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

section
variable {W : Structure.{0}} (I : kpair_convention_l.Interpretation W)
/-- Dense row-initial presentation of a finite-support Levy block.
The marked coordinate κ is always present (possibly with empty
row). Other finite many coordinates have arbitrary initial rows. -/
set_predicate VpLevyBlockCond / vp_levy_block_cond_m[𝒞] (ω D κ p) in W using I,(Extensional W) :=
  ⟪Formula.satisfies_isFunction_iff(p) ∧ Finite_d(ω,p) ∧ (∃ s,entry_sat_l(κ,s,p)) ∧
    ∀ ξ s,entry_sat_l(ξ,s,p) → ξ ∈ D ∧ ∃ m ∈ ω,Formula.satisfies_isFunctionFromTo_iff(s,m,ξ)⟫
end

/-- The actual block (finite row map) with reverse coordinatewise
initial sequence order. -/
structure VpLevyBlock (ω D κ B L : W.Domain) : Prop where
  members : ∀ p,W.mem p B↔VpLevyBlockCond J ω D κ p
  order : ∀ p q,Entry_d W p q L↔W.mem p B∧W.mem q B∧Fp_le_d J p q

include Z in
theorem vp_levy_block_order {ω D κ B L : W.Domain} (block : VpLevyBlock Z ω D κ B L) : Cond_order_d W B L B :=
  ⟨fun p hp=>(block.order p p).mpr ⟨hp,hp,Fp_le_d.refl_l J p⟩,
    fun p q r hp _hq hr pq qr=>(block.order p r).mpr ⟨hp,hr,((block.order p q).mp pq).2.2.trans_l J ((block.order q r).mp qr).2.2⟩,
    fun p _hp h=>(KP.mem_irrefl_d K B ((block.order p B).mp h).2.1).elim⟩

include Z in
theorem vp_levy_block_exists {ω D κ a : W.Domain} (hw : W.IsOmega ω) (κD : W.mem κ D)
    (κcard : W.IsUncountableCardinal J ω κ) (suc : W.SuccessorOf a κ)
    (bound : W.MemberSubset D a) :
    ∃ B L,VpLevyBlock Z ω D κ B L∧W.CardinalLessOrEqual J B κ := by
  -- Keep the existing public parameter for compatibility.
  have _ := κD
  obtain ⟨S,rows⟩ := ZF.fseq_space_exists_l J Z hw κ
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct Z J D S
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet Z X
  let ρ : Env W 3 := ⟨fun i=>[ω,D,κ].get i,fun _=>κ⟩
  let φ : UnarySchema 3 := {code:=closedₛ vp_levy_block_cond_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have sat p : φ.denote ρ p↔VpLevyBlockCond J ω D κ p := by
    simp only [φ,schema_eval]
    exact vp_levy_block_cond_sat_l J Z.1 _ _ _ _ _
  obtain ⟨B,br⟩ := ZF.separation_exists_d Z φ ρ Y
  have mem p : W.mem p B↔VpLevyBlockCond J ω D κ p := by
    refine (br p).trans ⟨fun h=>sat p |>.mp h.2,fun h=>⟨(pow p).mpr ?_,(sat p).mpr h⟩⟩
    intro a ap
    obtain ⟨u,s,pair⟩ := h.1.1 a ap
    obtain ⟨uD,m,hm,fs⟩ := h.2.2.2 u s ⟨a,pair,ap⟩
    have ub := (suc u).mp (bound u uD)
    have uκ : W.MemberSubset u κ := ub.elim (fun hu=>κcard.1.1.transitive.memberSubset hu)
      (fun eq=>fun x hx=>(Z.1.eq_of_same_members u κ eq) ▸ hx)
    have row : W.mem s S := (rows s).mpr ⟨m,hm,fs.1,fs.2.1,fun i hi=>by
      obtain ⟨x,xu,ix⟩ := fs.2.2 i hi
      exact ⟨x,uκ x xu,ix⟩⟩
    exact (prod a).mpr ⟨u,uD,s,row,pair⟩
  let Ψ : BinarySchema 0 := {code:=closedₛ fp_le_m (𝒞:=kpair_convention_l) (.bound 1) .newest}
  let η : Env W 0 := ⟨Fin.elim0,fun _=>κ⟩
  obtain ⟨L,_,lr⟩ := ZF.exists_setRelationOn_of_denote Z J Ψ η B
  have lread p q : Ψ.denote η p q↔Fp_le_d J p q := by
    simp only [Ψ,schema_eval]
    exact fp_le_sat_l J _ _ _
  have order p q := (lr p q).trans (and_congr_right fun _=>and_congr_right fun _=>lread p q)
  have hκ : W.IsInfiniteCardinal J ω κ := ⟨κcard.1,ZF.exists_inclusionInjection Z J (κcard.1.1.transitive ω κcard.2)⟩
  have sizea : W.CardinalLessOrEqual J a κ := ZF.infinite_insert_l J Z hw hκ (ZF.exists_inclusionInjection Z J (fun _ h=>h))
    (fun x=>(suc x).trans (or_congr Iff.rfl ⟨fun eq=>Z.1.eq_of_same_members x κ eq,fun eq=>eq ▸ fun _=>Iff.rfl⟩))
  obtain ⟨d,di⟩ := ZF.exists_inclusionInjection Z J bound
  obtain ⟨f,fi⟩ := sizea
  have sizeD := ZF.exists_compositionInjection Z J di fi
  have sizeS := ZF.fseq_bound_l J Z hw hκ (ZF.exists_inclusionInjection Z J (fun _ h=>h)) rows
  have sizeX := ZF.infinite_product_l J Z hw hκ sizeD sizeS prod
  have sizeB := finite_subsets_card_le_l J Z hw hκ sizeX (fun p hp=>⟨(pow p).mp ((br p).mp hp).1,((mem p).mp hp).2.1⟩)
  exact ⟨B,L,⟨mem,order⟩,sizeB⟩

#print axioms vp_levy_block_order
#print axioms vp_levy_block_exists
end UltimateL.HODSeat.RelativeDegree.Vopenka
