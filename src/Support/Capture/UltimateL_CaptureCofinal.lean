import UltimateL_CaptureWindows

/-!
# Rank windows for arbitrary (possibly nonstandard) ω

Instead of counting finite levels externally, use the induction principle
inside M. The induction set is explicitly separated using X, the two
rank levels and the base ordinal as parameters.
-/
namespace UltimateL.CaptureModel
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Stationary
open UltimateL.Prelim

universe u
variable {M : Structure.{u}} {r : M.Domain → M.Domain → Prop}
    {n m k : Nat} {A X Y U x y z ω κ W R G B T D : M.Domain}


variable {α β γ θ i p L : M.Domain}


theorem greatest_ambient (K : M.Models KP) (tr : M.TransitiveSet A) (e : Elem M r A X)
    (la : M.mem L A) (nt : NoTop M L)
    (max : ∀ U, M.mem U A → NoTop M U → Sub M U L) : M.mem L X := by
  let φ : Form 1 := .conj (noTopF 0)
    (.neg (.ex (.conj (noTopF 0) (.neg (subF 0 1)))))
  let v (z : M.Domain) := push z (fun i : Fin 0 => (i.elim0 : M.Domain))
  refine mem_of_definable e ⟨0,φ,fun i => i.elim0,fun i => i.elim0,la,?_,?_⟩
  · refine ⟨(noTopF_sat tr (v L) 0 la).mpr nt,?_⟩
    rintro ⟨u,ua,un,no⟩
    exact no ((subF_sat tr (push u (v L)) 0 1 ua).mpr
      (max _ ua ((noTopF_sat tr (push u (v L)) 0 ua).mp un)))
  · rintro u ua ⟨un,all⟩
    have ul := max u ua ((noTopF_sat tr (v u) 0 ua).mp un)
    have lu : Sub M L u := by
      apply Classical.byContradiction
      intro no
      exact all ⟨L,la,(noTopF_sat tr (push L (v u)) 0 la).mpr nt,
        fun h => no ((subF_sat tr (push L (v u)) 0 1 la).mp h)⟩
    exact K.1.eq_of_same_members _ _ (fun x => ⟨ul x,lu x⟩)

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem internal_level (Z : M.Models ZF) (hw : M.IsOmega ω)
    (tr : M.TransitiveSet A) (e : Elem M r A X)
    (base : V_d I α L) (iw : M.mem i ω) (add : M.IsOrdinalAddition I γ α i)
    (vr : V_d I γ R) (ra : M.mem R A) :
    (∀ U, NoTop M U → Sub M U R → Sub M U L) ∧
    (M.mem L X → M.mem R X) := by
  let P := fun j => ∀ η H, M.IsOrdinalAddition I η α j → V_d I η H → M.mem H A →
    (∀ U, NoTop M U → Sub M U H → Sub M U L) ∧ (M.mem L X → M.mem H X)
  apply hw.induction P _ _ _ i iw γ R add vr ra
  · obtainₛ D, h := ⟪j ∈ ω | ∀ η H, Formula.satisfies_isOrdinalAddition_iff(η,α,j) →
      v_sat_l(η,H) → H ∈ A →
      (∀ U, (∀ x ∈ U, ∃ y ∈ U, x ∈ y) → U ⊆ H → U ⊆ L) ∧ (L ∈ X → H ∈ X)⟫ using I
    exact ⟨D,h⟩
  · intro o empty η H sum vh _
    have eq := (ZF.ordinalAddition_zero_iff Z I empty).mp sum
    subst η
    have eq := ZF.v_unique_l I Z base vh
    subst H
    exact ⟨fun _ _ h => h,id⟩
  · intro m mw ih j jm η H sum vh ha
    have om := (hw.isOrdinal (ZF.modelsKP Z)).mem mw
    obtain ⟨μ,prev,succ⟩ := (ZF.ordinalAddition_successor_iff Z I om jm).mp sum
    obtain ⟨D,vd⟩ := ZF.v_exists_l I Z
      (ZF.ordinalAddition_isOrdinal Z I (v_ordinal_l _ base) om prev)
    have pow := ZF.v_successor_l I Z vd vh succ
    have dr := (pow D).mpr (Sub.refl _ _)
    obtain ⟨below,inX⟩ := ih _ _ prev vd (tr _ ha _ dr)
    refine ⟨?_,fun lx => power_mem (ZF.modelsKP Z) tr e (inX lx) ha pow⟩
    intro U nt ur
    apply below _ nt
    intro x hx
    obtain ⟨y,hy,xy⟩ := nt _ hx
    exact (pow _).mp (ur _ hy) x xy

theorem omega_cofinal_internal (Z : M.Models ZF) (hw : M.IsOmega ω) 
    (tr : M.TransitiveSet A) (e : Elem M r A X) (ba : Sub M B A) (casesB : B = A ∨ M.mem B X)
    (lim : M.IsLimitOrdinal α) (add : M.IsOrdinalAddition I β α ω)
    (rank : V_d I β B) :
    ∀ p, M.mem p B → ∃ U, M.mem U X ∧ M.mem U B ∧ M.mem p U := by
  obtain ⟨L,vl⟩ := ZF.v_exists_l I Z lim.1
  obtain ⟨ab,lb⟩ := add_omega_limit I Z hw lim.1 add
  obtain ⟨F,read,un⟩ := (ZF.ordinalAddition_limit_iff Z I
    (hw.isLimitOrdinal (ZF.modelsKP Z))).mp add
  have covers (p : M.Domain) (pb : M.mem p B) :
      ∃ U, M.mem U B ∧ M.mem p U ∧ M.TransitiveSet U ∧ (∀ Y, NoTop M Y → Sub M Y U → Sub M Y L) ∧
        (M.mem L X → M.mem U X) := by
    obtain ⟨η,V,eb,vv,pv⟩ := (ZF.v_limit_mem_l I Z rank lb.2.2 _).mp pb
    obtain ⟨γ,gf,eg⟩ := (un η).mp eb
    obtain ⟨i,iw,sum⟩ := (read γ).mp gf
    have gb := (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal (ZF.modelsKP Z)) add).mpr
      (.inr ⟨i,iw,sum⟩)
    obtain ⟨U,vu⟩ := ZF.v_exists_l I Z (lb.1.mem gb)
    have ub := ZF.v_mem_l I Z vu rank gb
    have pu := v_transitive_l I vu V (ZF.v_mem_l I Z vv vu eg) p pv
    exact ⟨U,ub,pu,v_transitive_l I vu,internal_level I Z hw tr e vl iw sum vu (ba _ ub)⟩
  have max : ∀ U, M.mem U B → NoTop M U → Sub M U L := by
    intro U ub nt
    obtain ⟨H,_,uh,ht,below,_⟩ := covers U ub
    exact below _ nt (ht U uh)
  have lb' := ZF.v_mem_l I Z vl rank ab
  have nt := limit_no_top I Z vl lim
  have lx : M.mem L X := by
    rcases casesB with rfl | bx
    · exact greatest_ambient (ZF.modelsKP Z) tr e lb' nt max
    · exact greatest_mem (ZF.modelsKP Z) tr e bx lb' nt max
  intro p hp
  obtain ⟨U,ub,pu,_,_,inX⟩ := covers p hp
  exact ⟨U,inX lx,ub,pu⟩

variable (C : M.Models ZFC) {a : Parameters M} {J : M.Domain}
local notation "Z₀" => ZFC.models_zf_l C
local notation "I₀" => kp_pair_l (ZF.modelsKP Z₀)

theorem named_low_windows
    (data : a.RankData I₀) (hx : a.HighCond I₀ X) : Windows M X a.low a.low := by
  have d1 := data.lamSucc.1.1.transitive _ data.lamSucc.2.1 _ data.deltaLam
  have d2 := data.lamSuccSucc.1.1.transitive _ data.lamSuccSucc.2.1 _ d1
  have w2 := data.lamSuccSucc.1.1.transitive _ d2 _ data.above
  have hw := data.towerData.omega
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z₀ I₀ hw (ZF.omega_cardinal_l I₀ Z₀ hw)
    ⟨data.lamSuccSucc.1, ZF.exists_inclusionInjection Z₀ I₀
      (data.lamSuccSucc.1.1.transitive _ w2)⟩
  exact limit_windows Z₀ data.lowRank (omega_cofinal_internal I₀ Z₀ hw
    (v_transitive_l I₀ data.highRank) hx.1 (data.low_sub Z₀) (.inr (hx.named_low data)) lim data.lowSum data.lowRank)


theorem named_high_windows (data : a.RankData I₀) (hx : a.HighCond I₀ X) :
    Windows M X a.high a.high :=
  limit_windows Z₀ data.highRank (omega_cofinal_internal I₀ Z₀ data.towerData.omega
    (v_transitive_l I₀ data.highRank) hx.1 (Sub.refl M a.high) (.inl rfl)
    data.thetaRegular.isLimitOrdinal data.highSum data.highRank)

end UltimateL.CaptureModel
