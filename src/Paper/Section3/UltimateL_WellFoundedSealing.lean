import UltimateL_WoodinSealing
import UltimateL_WellFoundedHull
import UltimateL_CountableBoxApplication
import UltimateL_FullBoxApplication

/-! # Internal Tower Sealing in externally well-founded models

Remark 3.5 is proved here without Steel's converse and without any
maximality input. The theorem for equality isolates the remaining
direction. No external countability of the original ground is needed.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.CoveringInternal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

/-- For a countable ground, the forcing test can use the actual
enumeration of this very model. No further elementary hull is taken. -/
theorem forces_countable {P U : M.Domain} (ord : Cond_order_d M P U P)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {n : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (v : Fin n → M.Domain) (names : ∀ i, Name_d M P (v i)) {p} (hp : M.mem p P)
    (valid : ∀ J, Generic_d M P U P J → J p →
      ∀ ξ : Env (extension_l M Z P U P J) n,
        (∀ i, Qval_d M P U P J (v i) (ξ.bound i)) → Formula.satisfies ξ φ) :
    Forces_d M P U P φ ⟨v,fun _ => p⟩ p := by
  obtain ⟨l,onto⟩ := count
  let ρ : Env M n := ⟨v,fun _ => p⟩
  obtain ⟨o,zero⟩ := KP.exists_empty (ZF.modelsKP Z)
  let η : Env M n := ⟨v,fun _ => o⟩
  have hn (t : Term n) : Name_d M P (t.eval η) := by
    cases t with
    | free _ => exact name_empty_l M (KP.exists_pair (ZF.modelsKP Z)) P o zero
    | bound i => exact names i
  apply (forces_env_l Z.1 φ closed η ρ (fun _ => rfl) p).mp
  apply Classical.byContradiction
  intro fail
  obtain ⟨q,hq,neg⟩ := regular_neg_witness_l (forces_regular_l ord Z φ η hn) hp
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hp)) fail
  obtain ⟨J,g,gj⟩ := internal_generic_l ord l onto hq.1 hq.2.1
  let ξ : Env (extension_l M Z P U P J) n := qenv_l Z η hn
  have values : Env_val_d Z η ξ := qenv_val_l Z η hn
  have hnφ := (forcing_truth_l ord Z g (.neg φ)
    (by simpa only [Definitional.Formula.FreeClosed] using closed) η ξ values).mp
    ⟨q,gj,(forces_neg_l Z.1 φ η q).mpr neg⟩
  exact (Formula.satisfies_neg_iff ξ φ).mp hnφ
    (valid J g (g.upward _ _ gj hp hq.2.2) ξ (fun i => values (.bound i)))

section Syntax
variable {E : Structure.{u}} (z : E.Models ZF)
local_alias "K" => kp_pair_l (ZF.modelsKP z)

/-- Literal forward-inclusion form of the same four-parameter formula. -/
set_predicate Includes / includes_m (a:4) bound in E using K, z.1 satisfies includes_sat_l :=
  ⟪∃ A q f w R x, Allowed(a[1] ,a[0] ,A) ∧ Diagram(a[0] ,a[2] ,A,q,f) ∧
    Reads(a[1] ,a[0] ,A,q,f,a[3] ,x) ∧ baire_sat_l(w,R) ∧ topPhi_sat_l(w,R,x)⟫

noncomputable def imageFormula : Bool → Formula 1 4
  | false => includes_m
  | true => seals_m

theorem image_closed (both : Bool) : (imageFormula both).FreeClosed := by
  cases both
  · exact includes_m_freeClosed
  · exact seals_m_freeClosed

theorem image_sat (both : Bool) (ξ : Env E 4) {H W T Γ : E.Domain}
    (eq : (fun i : Fin 4 => [H,W,T,Γ].get i) = ξ.bound)
    {A q f w R x : E.Domain}
    (ok : Allowed (E:=E) W H A) (d : Diagram (E:=E) H T A q f)
    (res : Reads (E:=E) W H A q f Γ x)
    (real : Baire_d K w R) (fw : TopPhi (M:=E) w R x)
    (bk : both = true → ∀ a, E.MemberSubset a R → UniversalBaire (M:=E) w R a → E.mem a x) :
    Formula.satisfies ξ (imageFormula both) := by
  cases both
  · apply (includes_sat_l z ξ).mpr
    change Includes z ξ.bound
    rw [← eq]
    exact ⟨A,q,f,w,R,x,ok,d,res,real,fw⟩
  · apply (seals_sat_l z ξ).mpr
    change Seals z ξ.bound
    rw [← eq]
    exact ⟨A,q,f,w,R,x,ok,d,res,real,fun a => ⟨fw a,fun h => bk rfl a h.1 h.2⟩⟩
end Syntax

/-- Only the Steel inclusion, in the countable well-founded tests. -/
structure WFSteel : Prop where
  countable : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ
  full : ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      FullSteel c.C order g c.omega rank carrier a R Γ


/-- The full tower part of WFSteel, independent of the countable tower. -/
def WFFullSteel : Prop := ∀ (c : Context.{u}), WellFounded c.M.mem → ∀ {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      FullSteel c.C order g c.omega rank carrier a R Γ

/-- If W is Vδ, only a full-tower test can occur. For the countable
tower the diagram lives in a strictly taller rank. This distinction
survives passage to the countable elementary hull. -/
def ReverseAt (δ W : M.Domain) : Prop :=
  WFSteel.{u} ∨ (V_d I δ W ∧ WFFullSteel.{u})

theorem Context.high (c : Context.{u}) : UnboundedInaccessibles c.C :=
  high_of_woodins c.C c.omega ((wd_proper_axiom_sat_l (pairs c.C) c.C.1).mpr c.pc)

section Generics
variable {P U : M.Domain} {J : M.Domain → Prop}
    (ord : Cond_order_d M P U P) (g : Generic_d M P U P J)
local_alias "D" => extension_l M Z P U P J
local_alias "ZD" => preserves_zf_l ord Z g

include ord g in
theorem image_generic_at (both : Bool)
    (wf : WellFounded M.mem)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain}
    (steel : both = true → ReverseAt C δ W) (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃) (gp : J p)
    (ξ : Env D 4)
    (val : ∀ i, Qval_d M P U P J ([n,t₁,t₂,t₃].get i) (ξ.bound i)) :
    Formula.satisfies ξ (imageFormula both) := by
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
  obtain ⟨sc,pc,real,good,⟨order,V,rank,alt⟩,X,Q,tab⟩ := data
  have table : Fe_table_d (M := M) false W P W X Q T := tab
  obtain ⟨enum,onto⟩ := count
  let c : Context.{u} := ⟨M,C,⟨enum,onto⟩,w,δ,real.1,sc,pc⟩
  have wd : Woodin_d I δ := c.woodin
  obtain ⟨ω,_,hω,above,regular,_,_,_⟩ := wd
  have same := hω.eq_l Z.1 real.1
  subst ω
  obtain ⟨wo,ro,go⟩ := parameters_low Z regular.isLimitOrdinal rank above real
    (Γ := Γ) (fun A hA => ((good A).mp hA).1)
  rcases alt with ⟨car,rfl⟩ | ⟨car,θ,lt,reg,rW⟩
  · let a := actualFull C order g real.1 c.woodin rank car
    let u := low C order g real.1 rank car a w wo
    let r := low C order g real.1 rank car a R ro
    let x := low C order g real.1 rank car a Γ go
    have max := Seed.full_maximality C wf enum onto c.high sc order g real.1 rank car a
    obtain ⟨re,fw⟩ := full_forward C order g real.1 rank car a max real good u r x rfl rfl rfl
    have eqe : e = a.e.map := funext (fun y => (ev y).unique_l ord Z g (a.ground y))
    subst e
    have read := (reads_iff Z ZD order g a.e hH a.quotient a.iso
      (fun q hq => ft_generic_point_l Z car g hq) (fun q hq => ((car q).mp (g.proper q hq).1).1)
      regular.isLimitOrdinal rank go (a.image Γ) _).mpr (a.copy x)
    exact image_sat ZD both ξ eq (allowed_iff Z ZD a.e hH a.quotient)
      (diagram_of_collapse Z ZD g a.e hH table a.quotient a.iso) read re fw
      (fun hb => by
        rcases steel hb with all | ⟨_,full⟩
        · exact all.full c wf order g rank car a R Γ real good u r x rfl rfl rfl
        · exact full c wf order g rank car a R Γ real good u r x rfl rfl rfl)
  · let s : Window c := ⟨V,rank,P,U,car,order,J,g⟩
    let a := actualTower C order g real.1 c.woodin rank car
    have max := countable_maximality_with_inaccessibles C wf enum onto c.high sc order g
      real.1 rank car a
    have fwCt := countable_forward C order g real.1 rank car a max real good
    have re := countable_reals C order g real.1 c.woodin rank car a real
    have eqe : e = a.e.map := funext (fun y => (ev y).unique_l ord Z g (a.ground y))
    subst e
    have points (p : M.Domain) (gp : J p) : ∃ y, M.mem y p := by
      obtain ⟨_,_,_,_,stat⟩ := ((car p).mp (g.proper p gp).1).1
      exact stat.2.2.1
    have sub := ZF.v_mono_l I Z rank rW (reg.isCardinal.1.transitive.memberSubset lt)
    have small (p : M.Domain) (gp : J p) := sub p (((car p).mp (g.proper p gp).1).1.1)
    obtain ⟨A,q,B,L,Y,f,quot,iso,fw,bk⟩ := ct_rank_collapse_l C real.1 c.woodin rank car
      order g a.e.map a.e.inj a.e.full a.ground lt reg rW (a.image W)
    have tr := ct_image_transitive_l C real.1 rank car order g (v_transitive_l I rW) (a.image W)
    have inW := (ft_image_member_l Z order g points (a.image Γ) (a.image W)).mpr (sub Γ go)
    obtain ⟨x,_,cx⟩ := fw (a.j Γ) inW
    have cp : Ct_copy_d C order g a.e.map (a.j Γ) x :=
      ⟨θ,W,a.j W,A,q,B,L,Y,f,rW,a.image W,tr,quot,iso,
        fun p hp => (fw p hp).imp fun _ y => y.2,bk,cx⟩
    have eqx := cp.unique_l C order g a.e.map ZD (a.copy (a.j Γ))
    subst x
    have read := (reads_iff Z ZD order g a.e hH quot iso points small
      reg.isLimitOrdinal rW (sub Γ go) (a.image Γ) _).mpr cx
    exact image_sat ZD both ξ eq (allowed_iff Z ZD a.e hH quot)
      (diagram_of_collapse Z ZD g a.e hH table quot iso) read re fwCt
      (fun hb => by
        rcases steel hb with all | ⟨smallRank,_⟩
        · exact all.countable c wf s a R Γ real good
        · exact False.elim (KP.mem_irrefl_d (ZF.modelsKP Z) W
            (ZF.v_mem_l I Z smallRank rW lt)))

include ord g in
theorem image_generic (both : Bool) (steel : both = true → WFSteel.{u})
    (wf : WellFounded M.mem)
    (count : ∃ l : Nat → M.Domain, Function.Surjective l)
    {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃) (gp : J p)
    (ξ : Env D 4)
    (val : ∀ i, Qval_d M P U P J ([n,t₁,t₂,t₃].get i) (ξ.bound i)) :
    Formula.satisfies ξ (imageFormula both) := by
  exact image_generic_at C ord g both wf count (fun h => .inl (steel h)) data names gp ξ val
end Generics

section Forcing
variable {P U : M.Domain}
    (wf : WellFounded M.mem) (both : Bool) (steel : both = true → WFSteel.{u})
    (ord : Cond_order_d M P U P)
include wf ord in
/-- Lift the generic argument to the original, possibly uncountable
well-founded ground. The names and the ground table are reflected
simultaneously with the forcing formula. -/
theorem image_forced_at {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain}
    (reverse : both = true → ReverseAt C δ W) (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃)
    (gen : Name_d M P n) (hp : M.mem p P) :
    Forces_d M P U P (imageFormula both) ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p := by
  let ρ : Env M 13 := ⟨fun i => [w,δ,P,U,W,T,R,Γ,p,n,t₁,t₂,t₃].get i,fun _ => p⟩
  have raw := (input_sat_l C Z.1 ρ).mpr ⟨data,names⟩
  let ns : Fin 4 → Term 13 := fun i => .bound ([9,10,11,12].get i)
  have named (i : Fin 4) : Name_d M P ((ns i).eval ρ) :=
    Fin.cases gen (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.1)
      (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.2.1)
        (Fin.cases (check_name_l M (check_range_l M Z) hp names.2.2.2)
          (fun k => k.elim0)))) i
  obtain ⟨N,CN,wn,cnt,η,tr⟩ := wf_env C wf ρ
  have cl := image_closed both
  have ne := (ZFC.models_zf_l CN).1
  obtain ⟨d,hd⟩ := (input_sat_l CN ne η).mp ((tr _ input_m_freeClosed).mp raw)
  have o : Cond_order_d N (η.bound 2) (η.bound 3) (η.bound 2) :=
    (cond_order_sat_l ne η (.bound 2) (.bound 3) (.bound 2)).mp
      ((tr _ (cond_order_m_freeClosed _ _ _ rfl rfl rfl)).mp
        ((cond_order_sat_l Z.1 ρ (.bound 2) (.bound 3) (.bound 2)).mpr ord))
  have hs (i : Fin 4) : Name_d N (η.bound 2) ((ns i).eval η) :=
    (name_sat_l N ne η (.bound 2) (ns i)).mp ((tr _ (name_m_freeClosed _ _ rfl rfl)).mp
      ((name_sat_l M Z.1 ρ (.bound 2) (ns i)).mpr (named i)))
  have hq : N.mem (η.bound 8) (η.bound 2) :=
    (Formula.satisfies_mem_iff η (.bound 8) (.bound 2)).mp
      ((tr _ (by simp only [Definitional.Formula.FreeClosed]; exact ⟨rfl,rfl⟩)).mp
        ((Formula.satisfies_mem_iff ρ (.bound 8) (.bound 2)).mpr hp))
  have tests : both = true → ReverseAt CN (η.bound 1) (η.bound 4) := by
    intro h
    rcases reverse h with all | ⟨low,full⟩
    · exact .inl all
    · have sat := (v_sat_l I Z.1 ρ (.bound 1) (.bound 4)).mpr low
      exact .inr ⟨(v_sat_l (pairs CN) ne η (.bound 1) (.bound 4)).mp
        ((tr _ (v_m_freeClosed _ _ _ rfl rfl)).mp sat),full⟩
  have forced := forces_countable CN o cnt _ cl _ hs hq (fun J g gj ξ values =>
    image_generic_at CN o g both wn cnt tests d hd gj ξ
      (Fin.cases (values 0) (Fin.cases (values 1)
        (Fin.cases (values 2) (Fin.cases (values 3) (fun k => k.elim0))))))
  have res := (force_at_sat_l _ ρ ns (.bound 2) (.bound 3) (.bound 2) (.bound 8)).mp
    ((tr _ (force_at_closed_l _ _ _ _ _ _ cl (fun _ => rfl) rfl rfl rfl rfl)).mpr
      ((force_at_sat_l _ η ns (.bound 2) (.bound 3) (.bound 2) (.bound 8)).mpr
        ((forces_env_l ne _ cl ⟨fun i => (ns i).eval η,fun _ => η.bound 8⟩ ⟨_,η.free⟩ (fun _ => rfl) _).mp forced)))
  have eq : (fun i => (ns i).eval ρ) = (fun i : Fin 4 => [n,t₁,t₂,t₃].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
  exact (forces_env_l Z.1 _ cl _ _ (congrFun eq) _).mp res

include wf steel ord in
theorem image_forced {w δ W T R Γ p n t₁ t₂ t₃ : M.Domain} (data : Hypotheses C w δ P U W T R Γ)
    (names : NameData (M := M) P W T Γ p n t₁ t₂ t₃)
    (gen : Name_d M P n) (hp : M.mem p P) :
    Forces_d M P U P (imageFormula both) ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p := by
  exact image_forced_at C wf both ord (fun h => .inl (steel h)) data names gen hp

def ForcedImage (both : Bool) (P U W Γ : M.Domain) : Prop :=
  ∃ T, Table C P W T ∧ ∀ p, M.mem p P →
    ∃ n t₁ t₂ t₃, Name_d M P n ∧ NameData (M := M) P W T Γ p n t₁ t₂ t₃ ∧
      Forces_d M P U P (imageFormula both) ⟨fun i => [n,t₁,t₂,t₃].get i,fun _ => p⟩ p

include wf ord in
theorem forced_image_at {w δ W R Γ : M.Domain}
    (reverse : both = true → ReverseAt C δ W)
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (data : TowerData C w δ P U W) : ForcedImage C both P U W Γ := by
  obtain ⟨X,Q,T,tab⟩ := fe_table_exists_l Z false W P W
  have table : Table C P W T := ⟨X,Q,tab⟩
  refine ⟨T,table,fun p hp => ?_⟩
  obtain ⟨n,name,entry⟩ := generic_name_l Z hp
  obtain ⟨t₁,h₁,_,_⟩ := zf_check_l M Z hp W
  obtain ⟨t₂,h₂,_,_⟩ := zf_check_l M Z hp T
  obtain ⟨t₃,h₃,_,_⟩ := zf_check_l M Z hp Γ
  have names : NameData (M := M) P W T Γ p n t₁ t₂ t₃ := ⟨entry,h₁,h₂,h₃⟩
  exact ⟨n,t₁,t₂,t₃,name,names,image_forced_at C wf both ord
    (δ := δ) (w := w) (R := R) reverse ⟨sc,pc,real,good,data,table⟩ names name hp⟩

include wf steel ord in
theorem forced_image {w δ W R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (data : TowerData C w δ P U W) : ForcedImage C both P U W Γ := by
  exact forced_image_at C wf both ord (fun h => .inl (steel h)) sc pc real good data

include wf steel in
/-- Theorem 3.4, both towers, internal forcing form. Given the explicit
remaining countable-model inputs, this statement applies to well-founded
ZFC structures and all conditions, with no generic as an argument. -/
theorem wf_image {w δ V R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedImage C both P U W Γ := by
  rcases carrier with full | ct
  · have data : TowerData C w δ P U V := ⟨order,V,rank,.inl ⟨full,rfl⟩⟩
    exact ⟨V,data,forced_image C wf both steel (ft_order_l Z full order) sc pc real good data⟩
  · obtain ⟨θ,W,reg,_,rW,δW⟩ := ZFC.v_regular_cover_l I C real.1 δ
    have lt := ZF.v_ordinal_height_l Z rW (v_ordinal_l I rank) δW
    have data : TowerData C w δ P U W := ⟨order,V,rank,.inr ⟨ct,θ,lt,reg,rW⟩⟩
    exact ⟨W,data,forced_image C wf both steel (ct_order_l Z ct order) sc pc real good data⟩

include wf in
/-- Remark 3.5, in forcing syntax for either stationary tower.
No maximality, reverse inclusion, or countability premise. -/
theorem remark35_wf {w δ V R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedImage C false P U W Γ :=
  wf_image C wf false (by intro impossible; contradiction) sc pc rank real good order carrier

include wf in
/-- Theorem 3.4 for the same models, conditional only on the
reverse inclusion in well-founded countable tests. -/
theorem theorem34_wf (rev : WFSteel.{u}) {w δ V R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  wf_image C wf true (fun _ => rev) sc pc rank real good order carrier

end Forcing
end UltimateL.Sealing
