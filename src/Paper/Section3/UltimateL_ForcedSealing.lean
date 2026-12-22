import UltimateL_SealingCode
import UltimateL_NativeTrace

/-!
# Tower Sealing: from countable tests to the forcing relation

Theorem 3.4 in the internal forcing language. `theorem34_forced` uses
the literal four-slot formula from SealingCode. It constructs all names
and a fixed checked membership table before testing the conditions.
The proof is conditional on the explicit `TowerInputs` and does not use
an external generic for the model of interest.
-/

namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

section Input
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate TowerData / towerData_m (w δ P U W) in M using I, Z.1 :=
  ⟪(∀ a b,entry_sat_l(a,b,U) ↔ a ∈ P ∧ b ∈ P ∧ ft_le_sat_l(a,b)) ∧
    ∃ V, v_sat_l(δ,V) ∧
      (((∀ a, a ∈ P ↔ Ft_cond_d(w,V,a)) ∧ Formula.satisfies_extensionalEq_iff_eq(W,V)) ∨
       ((∀ a, a ∈ P ↔ Ct_cond_d(w,V,a)) ∧ ∃ θ, δ ∈ θ ∧
         Formula.satisfies_isRegularCardinal_iff(θ) ∧ v_sat_l(θ,W)))⟫

set_predicate Table / table_m (P V T) in M using Z, Z.1, I :=
  ⟪∃ W Q, Formula.satisfies_isCartesianProduct_iff(W,V,V) ∧
      Formula.satisfies_isPowerSet_iff(Q,P) ∧ fn0_sat_l(W,Q,T) ∧
      ∀ w D, rd_entry0_sat_l(w,D,T) →
        ∀ a, a ∈ D ↔ a ∈ P ∧ ∃ f g, kpair_sat_l(w,f,g) ∧ Fe_compare_d[false] (V,a,f,g)⟫

set_predicate NameData / nameData_m (P W T Γ p n t₁ t₂ t₃) in M :=
  ⟪(∀ s a, entry_sat_l(s,a,n) ↔ a ∈ P ∧ check_sat_l(p,a,s)) ∧
    check_sat_l(p,W,t₁) ∧ check_sat_l(p,T,t₂) ∧ check_sat_l(p,Γ,t₃)⟫

set_predicate Hypotheses / hypotheses_m (w δ P U W T R Γ) in M using I, Z, Z.1, C :=
  ⟪supercompact_sat_l(δ) ∧
    (∀ α, Formula.satisfies_isOrdinal_iff(α) → ∃ β, α ∈ β ∧ woodin_sat_l(β)) ∧
    baire_sat_l(w,R) ∧ topGamma_sat_l(w,R,Γ) ∧
    TowerData(w,δ,P,U,W) ∧ Table(P,W,T)⟫

set_predicate Input / input_m (a:13) bound in M using C satisfies input_sat_l :=
  ⟪Hypotheses(a[0] ,a[1] ,a[2] ,a[3] ,a[4] ,a[5] ,a[6] ,a[7]) ∧
    NameData(a[2] ,a[4] ,a[5] ,a[7] ,a[8] ,a[9] ,a[10] ,a[11] ,a[12])⟫

/-- For a full-tower-only argument the diagram rank is literally
the rank `V_δ`. Carry this as a formula through the countable model criterion. -/
private noncomputable def scope_input_m : Bool → Formula 1 13
  | false => input_m
  | true => .conj input_m (v_m kpair_convention_l (.bound 1) (.bound 4))

private theorem scope_input_closed (fullOnly : Bool) : (scope_input_m fullOnly).FreeClosed := by
  cases fullOnly
  · exact input_m_freeClosed
  · exact ⟨input_m_freeClosed, v_m_freeClosed _ _ _ rfl rfl⟩

private theorem scope_input_sat (fullOnly : Bool) (ρ : Env M 13) :
    Formula.satisfies ρ (scope_input_m fullOnly) ↔
      Input C ρ.bound ∧ (fullOnly = true → V_d I (ρ.bound 1) (ρ.bound 4)) := by
  cases fullOnly
  · exact ⟨fun h => ⟨(input_sat_l C Z.1 ρ).mp h, by simp⟩,
      fun h => (input_sat_l C Z.1 ρ).mpr h.1⟩
  · change Formula.satisfies ρ (.conj input_m (v_m kpair_convention_l (.bound 1) (.bound 4))) ↔ _
    rw [Formula.satisfies_conj_iff, input_sat_l C Z.1 ρ,
      v_sat_l I Z.1 ρ (.bound 1) (.bound 4)]
    simp only [true_implies, Definitional.Term.eval]

end Input

/-- The countable tower's maximality and reverse-inclusion tests. -/
abbrev CountableTowerInputs : Prop :=
  ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      CountableMaximality c.C s.order s.generic c.omega s.rank s.carrier a ∧
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ

/-- The full tower's maximality and reverse-inclusion tests. -/
abbrev FullTowerInputs : Prop :=
  ∀ (c : Context.{u}) {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      FullMaximality c.C order g c.omega rank carrier a ∧
      FullSteel c.C order g c.omega rank carrier a R Γ

/-- The countable model tests needed for §3.4. A full-only test does not
request the countable tower's clause. -/
structure TowerScopeInputs (fullOnly : Bool) : Prop where
  woodin : ∀ c : Context.{u}, Woodin_d (pairs c.C) c.δ
  countable : fullOnly = false → CountableTowerInputs.{u}
  full : FullTowerInputs.{u}

/-- The original two-tower hypotheses for §3.4. No matching-collapse
or weak-sealing tests from §3.7 occur here. -/
structure TowerInputs : Prop where
  woodin : ∀ c : Context.{u}, Woodin_d (pairs c.C) c.δ
  countable : CountableTowerInputs.{u}
  full : FullTowerInputs.{u}

private theorem TowerInputs.scoped (h : TowerInputs.{u}) : TowerScopeInputs.{u} false :=
  ⟨h.woodin,fun _ => h.countable,h.full⟩

section Realization
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {P U : M.Domain} {J : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P J)
local_alias "D" => extension_l M Z P U P J
local_alias "ZD" => preserves_zf_l ord Z g

/-- A countable test of the four-slot formula. Both towers are handled
with their actual generic, using different bounds for the quotient. -/
private theorem semantic_sealing_scoped {fullOnly : Bool} (h : TowerScopeInputs.{u} fullOnly)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (atRank : fullOnly = true → V_d I δ W)
    (e : M.Domain → D.Domain) (ev : ∀ x, Gval_d M P U P J x (e x))
    {H : D.Domain} (hH : ∀ y, D.mem y H ↔ ∃ p, J p ∧ e p = y) :
    Seals ZD (fun k => [H,e W,e T,e Γ].get k) := by
  obtain ⟨sc,pc,real,good,⟨order,V,rank,alt⟩,X,Q,tab⟩ := data
  have table : Fe_table_d (M := M) false W P W X Q T := tab
  let c : Context.{u} := ⟨M,C,count,w,δ,real.1,sc,pc⟩
  have wd : Woodin_d I δ := h.woodin c
  obtain ⟨ω,_,hω,above,regular,_,_,_⟩ := wd
  have eq := hω.eq_l Z.1 real.1
  subst ω
  have low := (parameters_low Z regular.isLimitOrdinal rank above real
    (Γ := Γ) (fun A hA => ((good A).mp hA).1)).2.2
  rcases alt with ⟨car,rfl⟩ | ⟨car,θ,lt,reg,rW⟩
  · let a := actualFull C order g real.1 (h.woodin c) rank car
    obtain ⟨max,steel⟩ := h.full c order g rank car a R Γ real good
    obtain ⟨u,r,x,_,_,cx,re,top⟩ := full_sealing C order g real.1 (h.woodin c)
      rank car a max real good steel
    have eqe : e = a.e.map := funext (fun y => (ev y).unique_l ord Z g (a.ground y))
    subst e
    exact (seals_iff Z ZD order g a.e hH table a.quotient a.iso
      (fun p hp => ft_generic_point_l Z car g hp) (fun p hp => ((car p).mp (g.proper p hp).1).1)
      regular.isLimitOrdinal rank low (a.image Γ)).mpr ⟨u,r,x,cx,re,top⟩
  · let s : Window c := ⟨V,rank,P,U,car,order,J,g⟩
    let a := actualTower C order g real.1 (h.woodin c) rank car
    have both : fullOnly = false := by
      cases fullOnly
      · rfl
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) W (ZF.v_mem_l I Z (atRank rfl) rW lt)).elim
    obtain ⟨max,steel⟩ := h.countable both c s a R Γ real good
    obtain ⟨re,top⟩ := countable_sealing C order g real.1 (h.woodin c) rank car
      a max real good steel
    have eqe : e = a.e.map := funext (fun y => (ev y).unique_l ord Z g (a.ground y))
    subst e
    have points (p : M.Domain) (gp : J p) : ∃ y, M.mem y p := by
      obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p gp).1).1
      exact stat.2.2.1
    have sub := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset lt)
    have small (p : M.Domain) (gp : J p) := sub p (((car p).mp (g.proper p gp).1).1.1)
    obtain ⟨A,q,B,L,Y,f,quot,iso,fw,bk⟩ := ct_rank_collapse_l C real.1 (h.woodin c) rank car
      order g a.e.map a.e.inj a.e.full a.ground lt reg rW (a.image W)
    have tr := ct_image_transitive_l C real.1 rank car order g (v_transitive_l I rW) (a.image W)
    have inW := (ft_image_member_l Z order g points (a.image Γ) (a.image W)).mpr (sub Γ low)
    obtain ⟨x,_,cx⟩ := fw (a.j Γ) inW
    have cp : Ct_copy_d C order g a.e.map (a.j Γ) x :=
      ⟨θ,W,a.j W,A,q,B,L,Y,f,rW,a.image W,tr,quot,iso,
        fun p hp => (fw p hp).imp fun _ y => y.2,bk,cx⟩
    have eqx := cp.unique_l C order g a.e.map ZD (a.copy (a.j Γ))
    subst x
    exact (seals_iff Z ZD order g a.e hH table quot iso points small
      reg.isLimitOrdinal rW (sub Γ low) (a.image Γ)).mpr ⟨_,_,_,cx,re,top⟩

theorem semantic_sealing (h : TowerInputs.{u})
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (e : M.Domain → D.Domain) (ev : ∀ x, Gval_d M P U P J x (e x))
    {H : D.Domain} (hH : ∀ y, D.mem y H ↔ ∃ p, J p ∧ e p = y) :
    Seals ZD (fun k => [H,e W,e T,e Γ].get k) :=
  semantic_sealing_scoped C ord g h.scoped count data (by simp) e ev hH

include ord g in
/-- The valuation of the actual canonical generic name is the set J.
The other three names are check names at the very same condition. -/
private theorem names_seal_scoped {fullOnly : Bool} (h : TowerScopeInputs.{u} fullOnly)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (atRank : fullOnly = true → V_d I δ W)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃) (gp : J p)
    (ξ : Env D 4)
    (val : ∀ i, Qval_d M P U P J ([n,t₁,t₂,t₃].get i) (ξ.bound i)) :
    Formula.satisfies ξ seals_m := by
  obtain ⟨entries,h₁,h₂,h₃⟩ := names
  obtain ⟨e,ck,_,_⟩ := check_map_l ord Z g gp
  have ev x := (gval_check_map_l ord Z g gp e ck x (e x)).mpr rfl
  have hH y : D.mem y (ξ.bound 0) ↔ ∃ a, J a ∧ e a = y := by
    constructor
    · intro hy
      obtain ⟨s,a,sa,ga,sy⟩ := (qval_mem_l ord Z g (val 0)).mp hy
      exact ⟨a,ga,qval_unique_l (ck a s ((entries s a).mp sa).2) sy⟩
    · rintro ⟨a,ga,rfl⟩
      obtain ⟨s,check,_,_⟩ := zf_check_l M Z (g.proper p gp).1 a
      exact (qval_mem_l ord Z g (val 0)).mpr
        ⟨s,a,(entries s a).mpr ⟨(g.proper a ga).1,check⟩,ga,ck a s check⟩
  have e₁ : e W = ξ.bound 1 := qval_unique_l (ck W t₁ h₁) (val 1)
  have e₂ : e T = ξ.bound 2 := qval_unique_l (ck T t₂ h₂) (val 2)
  have e₃ : e Γ = ξ.bound 3 := qval_unique_l (ck Γ t₃ h₃) (val 3)
  have eq : (fun i : Fin 4 => [ξ.bound 0,e W,e T,e Γ].get i) = ξ.bound :=
    funext (Fin.cases rfl (Fin.cases e₁ (Fin.cases e₂ (Fin.cases e₃ (fun i => i.elim0)))))
  apply (seals_sat_l ZD ξ).mpr
  change Seals ZD ξ.bound
  rw [← eq]
  exact semantic_sealing_scoped C ord g h count data atRank e ev hH

include ord g in
theorem names_seal (h : TowerInputs.{u})
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃) (gp : J p)
    (ξ : Env D 4)
    (val : ∀ i, Qval_d M P U P J ([n,t₁,t₂,t₃].get i) (ξ.bound i)) :
    Formula.satisfies ξ seals_m :=
  names_seal_scoped C ord g h.scoped count data (by simp) names gp ξ val

include ord in
/-- Internal forcing assertion, for any ground model and any positive
condition. There is no countability hypothesis on the ground. -/
private theorem forces_seals_scoped {fullOnly : Bool} (h : TowerScopeInputs.{u} fullOnly)
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (atRank : fullOnly = true → V_d I δ W)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃)
    (gen : Name_d M P n) (hp : M.mem p P) :
    Forces_d M P U P seals_m ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p := by
  let ρ : Env M 13 := ⟨fun i => [w,δ,P,U,W,T,R,Γ,p,n,t₁,t₂,t₃].get i,fun _ => p⟩
  have raw := (scope_input_sat C fullOnly ρ).mpr ⟨⟨data,names⟩,atRank⟩
  let ns : Fin 4 → Term 13 := fun i => .bound ([9,10,11,12].get i)
  have named (i : Fin 4) : Name_d M P ((ns i).eval ρ) :=
    Fin.cases gen (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.1)
      (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.2.1)
        (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.2.2)
          (fun k => k.elim0)))) i
  have force := forces_of_countable_generics_l (Γ := ZFC)
    seals_m seals_m_freeClosed (scope_input_m fullOnly) (scope_input_closed fullOnly) ns
    (.bound 2) (.bound 3) (.bound 2) (.bound 8)
    (fun _ => rfl) rfl rfl rfl rfl
    (fun N ZN CN count η order _ _ _ hraw J g' hp' ξ val => by
      obtain ⟨⟨d,hd⟩,rank⟩ := (scope_input_sat CN fullOnly η).mp hraw
      apply names_seal_scoped CN order g' h count d rank hd hp' ξ
      exact Fin.cases (val 0) (Fin.cases (val 1)
        (Fin.cases (val 2) (Fin.cases (val 3) (fun k => k.elim0)))))
    Z C ρ ord named hp (fun (eq : p = P) => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp)) raw
  have eq : (fun i => (ns i).eval ρ) = (fun i : Fin 4 => [n,t₁,t₂,t₃].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
  exact (forces_env_l Z.1 _ seals_m_freeClosed _ _ (congrFun eq) _).mp force

include ord in
theorem forces_seals (h : TowerInputs.{u})
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃)
    (gen : Name_d M P n) (hp : M.mem p P) :
    Forces_d M P U P seals_m ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p :=
  forces_seals_scoped C ord h.scoped data (by simp) names gen hp

/-- Check names here are anchored at p, as is the canonical generic
name. The same table and same rank work for every p. -/
def ForcedSealing (P U W Γ : M.Domain) : Prop :=
  ∃ T, Table C P W T ∧ ∀ p, M.mem p P →
    ∃ n t₁ t₂ t₃, Name_d M P n ∧ NameData (M := M) P W T Γ p n t₁ t₂ t₃ ∧
      Forces_d M P U P seals_m ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p

include ord in
/-- The full-only instance uses the same table and the same forcing
formula, with the full rank preserved in the countable test. -/
theorem forced_sealing_scoped {fullOnly : Bool} (h : TowerScopeInputs.{u} fullOnly) {w δ W R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (data : TowerData C w δ P U W) (atRank : fullOnly = true → V_d I δ W) :
    ForcedSealing C P U W Γ := by
  obtain ⟨X,Q,T,tab⟩ := fe_table_exists_l Z false W P W
  have table : Table C P W T := ⟨X,Q,tab⟩
  refine ⟨T,table,fun p hp => ?_⟩
  obtain ⟨n,name,entry⟩ := generic_name_l Z hp
  obtain ⟨t₁,h₁,_,_⟩ := zf_check_l M Z hp W
  obtain ⟨t₂,h₂,_,_⟩ := zf_check_l M Z hp T
  obtain ⟨t₃,h₃,_,_⟩ := zf_check_l M Z hp Γ
  have names : NameData (M := M) P W T Γ p n t₁ t₂ t₃ := ⟨entry,h₁,h₂,h₃⟩
  exact ⟨n,t₁,t₂,t₃,name,names,forces_seals_scoped C ord h
    (δ := δ) (w := w) (R := R) ⟨sc,pc,real,good,data,table⟩ atRank names name hp⟩

include ord in
theorem forced_sealing (h : TowerInputs.{u}) {w δ W R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (data : TowerData C w δ P U W) : ForcedSealing C P U W Γ :=
  forced_sealing_scoped C ord h.scoped sc pc real good data (by simp)

/-- Theorem 3.4, both towers, internal forcing form. Given the explicit
remaining countable-model inputs, this statement applies to arbitrary
ZFC structures and all conditions, with no generic as an argument. -/
theorem theorem34_forced (h : TowerInputs.{u}) {w δ V R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ := by
  rcases carrier with full | ct
  · have data : TowerData C w δ P U V := ⟨order,V,rank,.inl ⟨full,rfl⟩⟩
    exact ⟨V,data,forced_sealing C (ft_order_l Z full order) h sc pc real good data⟩
  · obtain ⟨θ,W,reg,_,rW,δW⟩ := ZFC.v_regular_cover_l I C real.1 δ
    have lt := ZF.v_ordinal_height_l Z rW (v_ordinal_l I rank) δW
    have data : TowerData C w δ P U W := ⟨order,V,rank,.inr ⟨ct,θ,lt,reg,rW⟩⟩
    exact ⟨W,data,forced_sealing C (ct_order_l Z ct order) h sc pc real good data⟩

end Realization

end UltimateL.Sealing
