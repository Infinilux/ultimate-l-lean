import UBScaleBadShell
import YesMetaZFC.SetTheory.Stationary.CountableSharpShellQuotient
import YesMetaZFC.Model.Forcing.Functions.ValueIsomorphism

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

noncomputable def signedQuery_m (φ : Formula 1 3) (s : Bool) : Formula 1 3 :=
  .conj (fn0_m (.bound 0) (.bound 0) (.bound 2)) (if s then φ else .neg φ)

theorem signedQuery_closed (φ : Formula 1 3) (closed : φ.FreeClosed) (s : Bool) :
    (signedQuery_m φ s).FreeClosed := by
  cases s <;> simp only [signedQuery_m, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,closed⟩
  · exact ⟨fn0_m_freeClosed _ _ _ rfl rfl rfl,closed⟩

noncomputable def signedQueryForce_m (φ : Formula 1 3) (s : Bool) : Formula 1 7 :=
  .existsE (.existsE (.conj (check_m (.bound 6) (.bound 4) (.bound 1))
    (.conj (check_m (.bound 6) (.bound 5) .newest)
      (force_at_m (signedQuery_m φ s) (fun i => ([.bound 1,.newest,.bound 7] : List (Term 9)).get i)
        (.bound 2) (.bound 3) (.bound 2) (.bound 8)))))

theorem signedQueryForce_closed (φ : Formula 1 3) (closed : φ.FreeClosed) (s : Bool) :
    (signedQueryForce_m φ s).FreeClosed := by
  simp only [signedQueryForce_m,Definitional.Formula.FreeClosed]
  exact ⟨check_m_freeClosed _ _ _ rfl rfl rfl,check_m_freeClosed _ _ _ rfl rfl rfl,
    force_at_closed_l _ _ _ _ _ _ (signedQuery_closed φ closed s)
      (fun i => Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) rfl rfl rfl rfl⟩

theorem signedQueryForce_read (hE : Extensional M) (φ : Formula 1 3) (closed : φ.FreeClosed)
    (s : Bool) (ρ : Env M 7) :
    Formula.satisfies ρ (signedQueryForce_m φ s) ↔ ∃ u v,
      Check_d M (ρ.bound 4) (ρ.bound 2) u ∧ Check_d M (ρ.bound 4) (ρ.bound 3) v ∧
      Forces_d M (ρ.bound 0) (ρ.bound 1) (ρ.bound 0) (signedQuery_m φ s)
        ⟨fun i => [u,v,ρ.bound 5].get i,fun _ => u⟩ (ρ.bound 6) := by
  simp only [signedQueryForce_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    check_sat_l M hE,force_at_sat_l]
  apply exists_congr; intro u
  apply exists_congr; intro v
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  exact forces_env_l hE _ (signedQuery_closed φ closed s) _ _ (fun i => Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))) i) _

variable (Z : M.Models ZF)
theorem signedQuery_accepted {Q T b p w a τ : M.Domain}
    (O : Cond_order_d M Q T Q) {G : M.Domain → Prop} (g : Generic_d M Q T Q G)
    (_gb : G b) (gp : G p) (φ : Formula 1 3) (closed : φ.FreeClosed) (s : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,a,b,τ,p].get i,fun _ => b⟩ : Env M 7)
      (signedQueryForce_m φ s))
    (e : M.Domain → (extension_l M Z Q T Q G).Domain)
    (ec : ∀ u t, Check_d M b u t → Qval_d M Q T Q G t (e u))
    {r : (extension_l M Z Q T Q G).Domain} (rv : Qval_d M Q T Q G τ r) :
    Fn0_d (e w) (e w) r ∧ (if s then Formula.satisfies
      (⟨fun i => [e w,e a,r].get i,fun _ => e w⟩ : Env (extension_l M Z Q T Q G) 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e w,e a,r].get i,fun _ => e w⟩ φ) := by
  let arg : Env M 7 := ⟨fun i => [Q,T,w,a,b,τ,p].get i,fun _ => b⟩
  obtain ⟨u,v,cu,cv,f⟩ := (signedQueryForce_read Z.1 φ closed s arg).mp force
  let L := extension_l M Z Q T Q G
  let ZL := preserves_zf_l O Z g
  let ρ : Env M 3 := ⟨fun i => [u,v,τ].get i,fun _ => u⟩
  let η : Env L 3 := ⟨fun i => [e w,e a,r].get i,fun _ => e w⟩
  have env : Env_val_d Z ρ η := by
    intro t
    cases t with
    | bound i => exact Fin.cases (ec w u cu) (Fin.cases (ec a v cv) (Fin.cases rv (fun i => Fin.elim0 i))) i
    | free _ => exact ec w u cu
  change Forces_d M Q T Q (signedQuery_m φ s) ρ p at f
  have sat := (forcing_truth_l O Z g (signedQuery_m φ s) (signedQuery_closed φ closed s) ρ η env).mp ⟨p,gp,f⟩
  obtain ⟨fn,sign⟩ := (Formula.satisfies_conj_iff ..).mp sat
  refine ⟨(fn0_sat_l ZL.1 η ..).mp fn,?_⟩
  cases s
  · exact (Formula.satisfies_neg_iff ..).mp sign
  · exact sign

section Common
variable {N : Structure.{u}} (W : N.Models ZF)
variable (e : CheckedMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem read_real_from_entries {Q T b w τ : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M Q T Q) (gen : Generic_d M Q T Q G) (gb : G b)
    (k : CheckedMap M (extension_l M Z Q T Q G))
    (kc : ∀ a t, Check_d M b a t → Qval_d M Q T Q G t (k.map a))
    (l : CheckedMap (extension_l M Z Q T Q G) N)
    (base : ∀ a, l.map (k.map a)=e.map a)
    {r : (extension_l M Z Q T Q G).Domain} (rv : Qval_d M Q T Q G τ r)
    (rf : Fn0_d (k.map w) (k.map w) r)
    {x : N.Domain} (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x ↔ ∃ p, G p ∧ Nentry_d Q T Q b τ i j p)) :
    x=l.map r := by
  let ZE := preserves_zf_l O Z gen
  have fn := fn0_function_l (ZF.modelsKP W) xf
  have lf := checked_function ZE W l (fn0_function_l (ZF.modelsKP ZE) rf)
  exact fn.1.1.eq_of_pairMember_iff W.1 lf.1.1 (fun i j => by
    constructor
    · intro ij
      obtain ⟨a,aw,rfl⟩ := (e.full w i).mp (fn.input_mem_of_pairMember ij)
      obtain ⟨c,cw,rfl⟩ := (e.full w j).mp (fn.output_mem_of_pairMember ij)
      have rd := (nentry_truth_l Z O gen gb rv k.map kc a c).mp ((rows a c aw cw).mp ij)
      change Rd_entry_d (e.map a) (e.map c) (l.map r)
      simpa only [base] using (checked_rd_iff ZE W l (k.map a) (k.map c) r).mp rd
    · intro ij
      obtain ⟨i,iw,rfl⟩ := (l.full (k.map w) i).mp (lf.input_mem_of_pairMember ij)
      obtain ⟨j,jw,rfl⟩ := (l.full (k.map w) j).mp (lf.output_mem_of_pairMember ij)
      obtain ⟨a,aw,rfl⟩ := (k.full w i).mp iw
      obtain ⟨c,cw,rfl⟩ := (k.full w j).mp jw
      have rd := (checked_rd_iff ZE W l (k.map a) (k.map c) r).mpr ij
      change Rd_entry_d (l.map (k.map a)) (l.map (k.map c)) x
      simpa only [base] using (rows a c aw cw).mpr ((nentry_truth_l Z O gen gb rv k.map kc a c).mpr rd))

end Common
#print axioms signedQuery_accepted
#print axioms read_real_from_entries
section Factor
variable (CM : M.Models ZFC)
local_alias "ZC" => ZFC.models_zf_l CM
local_alias "IC" => kp_pair_l (ZF.modelsKP ZC)
variable {P R Q T b τ κ w a : M.Domain}
    {G : M.Domain → Prop} (O : Cond_order_d M P R P) (gen : Generic_d M P R P G)
    (OQ : Cond_order_d M Q T Q) (gb : G b)
local_alias "E" => extension_l M ZC P R P G
local_alias "ZE" => preserves_zf_l O ZC gen
variable (e : CheckedMap M E)
    (ec : ∀ a t, Check_d M b a t → Qval_d M P R P G t (e.map a))
variable {H x : E.Domain}
local_alias "Gsmall" => (fun q : M.Domain => E.mem (e.map q) H)
local_alias "L" => extension_l M ZC Q T Q Gsmall

include CM O gen OQ gb e ec in
theorem accepted_query_in_same_ambient
    (oκ : M.IsOrdinal κ) (size : M.CardinalLessOrEqual IC P κ)
    (small : Generic_d M Q T Q Gsmall) (sub : E.MemberSubset H (e.map Q))
    {β p : M.Domain} (hb : Gsmall β) (hp : Gsmall p)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (sign : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
      (signedQueryForce_m φ sign))
    (nameτ : Name_d M Q τ)
    (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x ↔ ∃ p, Gsmall p ∧ Nentry_d Q T Q β τ i j p))
    (absolute : ∀ (k : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k.map a)=e.map a) → ∀ r,
      Fn0_d (k.map w) (k.map w) r →
      (Formula.satisfies (⟨fun i => [k.map w,k.map a,r].get i,fun _ => k.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ φ := by
  obtain ⟨name,_,hv⟩ := value_name_l H
  obtain ⟨c,hc,k,ki,kf,kc,kg,D,U,t,A,J,OU,jgen,jt,top,dense,sz,iso⟩ :=
    cr_shell_quotient_l ZC O OQ oκ size gen gb e.map e.inj e.full ec hv sub small
  let ZL := preserves_zf_l OQ ZC small
  let F := extension_l L ZL D U D J
  let ZF₀ := preserves_zf_l OU ZL jgen
  obtain ⟨l,lc,lf,li⟩ := check_map_l OU ZL jgen jt
  have lg z := (gval_check_map_l OU ZL jgen jt l lc z (l z)).mpr rfl
  obtain ⟨f,fm,fi,fo,fg⟩ := iso
  have base a : f (l (k a))=e.map a :=
    ((fg a _).mp (lg (k a))).unique_l O ZC gen ((gval_check_map_l O ZC gen gb e.map ec a (e.map a)).mpr rfl)
  have ff a x : E.mem x (f a) ↔ ∃ c, F.mem c a ∧ f c=x := by
    obtain ⟨c,rfl⟩ := fo x
    exact ⟨fun h => ⟨c,(fm c a).mpr h,rfl⟩,fun ⟨d,h,eq⟩ => eq ▸ (fm d a).mp h⟩
  let km : CheckedMap M L := ⟨k,ki,kf⟩
  let lm : CheckedMap L E := ⟨f ∘ l,(fi.comp li),fun a y => by
    rw [show (f ∘ l) a=f (l a) from rfl,ff]
    constructor
    · rintro ⟨c,ca,cy⟩
      obtain ⟨d,da,eq⟩ := (lf a c).mp ca
      exact ⟨d,da,(congrArg f eq).trans cy⟩
    · rintro ⟨d,da,eq⟩
      exact ⟨l d,(lf a (l d)).mpr ⟨d,da,rfl⟩,eq⟩⟩
  have kb a t (chk : Check_d M β a t) : Qval_d M Q T Q Gsmall t (k a) := by
    obtain ⟨v,vv⟩ := name_value_l (R:=T) (z:=Q) (U:=Gsmall)
      (check_name_l M (check_range_l M ZC) (small.proper β hb).1 chk)
    exact (kg a).unique_l OQ ZC small ⟨β,t,hb,chk,vv⟩ ▸ vv
  obtain ⟨r,rv⟩ := name_value_l (R:=T) (z:=Q) (U:=Gsmall) nameτ
  obtain ⟨rf,ans⟩ := signedQuery_accepted ZC OQ small hb hp φ closed sign force k kb rv
  have eq := read_real_from_entries ZC ZE e OQ small hb km kb lm base rv rf xf rows
  have truth := absolute km lm base r rf
  cases sign
  · exact eq.symm ▸ (not_congr truth).mp ans
  · exact eq.symm ▸ truth.mp ans

#print axioms accepted_query_in_same_ambient
end Factor

end UltimateL.HODSeat.UBScaleSource

