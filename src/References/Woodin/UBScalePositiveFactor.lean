import UBScaleFiniteAccepted

namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
section Common
variable {N : Structure.{u}} (W : N.Models ZF)
variable (e : CheckedMap M N)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem read_real_from_positive_entries {Q T b w τ : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M Q T Q) (gen : Generic_d M Q T Q G) (gb : G b)
    (k : CheckedMap M (extension_l M Z Q T Q G))
    (kc : ∀ a t, Check_d M b a t → Qval_d M Q T Q G t (k.map a))
    (l : CheckedMap (extension_l M Z Q T Q G) N)
    (base : ∀ a, l.map (k.map a)=e.map a)
    {r : (extension_l M Z Q T Q G).Domain} (rv : Qval_d M Q T Q G τ r)
    (rf : Fn0_d (k.map w) (k.map w) r)
    {x : N.Domain} (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x → ∃ p, G p ∧ Nentry_d Q T Q b τ i j p)) :
    x=l.map r := by
  let ZE := preserves_zf_l O Z gen
  have fn := fn0_function_l (ZF.modelsKP W) xf
  have lf := checked_function ZE W l (fn0_function_l (ZF.modelsKP ZE) rf)
  exact fn.1.1.eq_of_pairMember_iff W.1 lf.1.1 (fun i j => by
    constructor
    · intro ij
      obtain ⟨a,aw,rfl⟩ := (e.full w i).mp (fn.input_mem_of_pairMember ij)
      obtain ⟨c,cw,rfl⟩ := (e.full w j).mp (fn.output_mem_of_pairMember ij)
      have rd := (nentry_truth_l Z O gen gb rv k.map kc a c).mp (rows a c aw cw ij)
      change Rd_entry_d (e.map a) (e.map c) (l.map r)
      simpa only [base] using (checked_rd_iff ZE W l (k.map a) (k.map c) r).mp rd
    · intro ij
      have iw : N.mem i (e.map w) := by
        rw [← base w]
        exact lf.input_mem_of_pairMember ij
      obtain ⟨c,cw,ic⟩ := fn.2.2 i iw
      obtain ⟨a,aw,rfl⟩ := (e.full w i).mp iw
      obtain ⟨d,dw,rfl⟩ := (e.full w c).mp cw
      have rd := (nentry_truth_l Z O gen gb rv k.map kc a d).mp (rows a d aw dw ic)
      have other : Rd_entry_d (e.map a) (e.map d) (l.map r) := by
        simpa only [base] using (checked_rd_iff ZE W l (k.map a) (k.map d) r).mp rd
      exact (lf.1.2 _ _ _ other ij) ▸ ic)


end Common

#print axioms read_real_from_positive_entries

/-- The actual intermediary used by a positive shell: an internal small
dense basis in the exact quotient, and the isomorphism over every value
of the entire lower extension, including its newly added reals. -/
structure NativeShellFactor {L E : Structure.{u}} (ZL : L.Models ZF) (bound : L.Domain)
    (l : CheckedMap L E) where
  D : L.Domain
  U : L.Domain
  t : L.Domain
  A : L.Domain
  J : L.Domain → Prop
  order : Cond_order_d L D U D
  generic : Generic_d L D U D J
  accepted : J t
  top : ∀ x, L.mem x D → Entry_d L x t U
  dense : Dense_set_d L D U D A
  size : L.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZL)) A bound
  iso : Miso_over_d (extension_l L ZL D U D J) E
    (Gval_d L D U D J) (fun a x => l.map a = x)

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
theorem accepted_positive_query_with_checks
    (oκ : M.IsOrdinal κ) (size : M.CardinalLessOrEqual IC P κ)
    (small : Generic_d M Q T Q Gsmall) (sub : E.MemberSubset H (e.map Q))
    {β p : M.Domain} (hb : Gsmall β) (hp : Gsmall p)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (sign : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
      (signedQueryForce_m φ sign))
    (nameτ : Name_d M Q τ)
    (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x → ∃ p, Gsmall p ∧ Nentry_d Q T Q β τ i j p))
    (absolute : ∀ (k : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, Gval_d M Q T Q Gsmall a (k.map a)) →
      (∀ a, l.map (k.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ ZC small) (k.map κ) l → ∀ r,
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
  have eq := read_real_from_positive_entries ZC ZE e OQ small hb km kb lm base rv rf xf rows
  have lowerIso : Miso_over_d F E (Gval_d L D U D J) (fun a y => lm.map a = y) := by
    refine ⟨f,fm,fi,fo,fun a y => ?_⟩
    exact ⟨fun hy => congrArg f ((lg a).unique_l OU ZL jgen hy),
      fun eq => (fi eq).symm ▸ lg a⟩
  have factor : NativeShellFactor ZL (km.map κ) lm :=
    ⟨D,U,t,A,J,OU,jgen,jt,top,dense,sz,lowerIso⟩
  have truth := absolute km lm kg base factor r rf
  cases sign
  · exact eq.symm ▸ (not_congr truth).mp ans
  · exact eq.symm ▸ truth.mp ans

include CM O gen OQ gb e ec in
theorem accepted_positive_query_with_quotient
    (oκ : M.IsOrdinal κ) (size : M.CardinalLessOrEqual IC P κ)
    (small : Generic_d M Q T Q Gsmall) (sub : E.MemberSubset H (e.map Q))
    {β p : M.Domain} (hb : Gsmall β) (hp : Gsmall p)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (sign : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
      (signedQueryForce_m φ sign))
    (nameτ : Name_d M Q τ)
    (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x → ∃ p, Gsmall p ∧ Nentry_d Q T Q β τ i j p))
    (absolute : ∀ (k : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k.map a)=e.map a) →
      NativeShellFactor (preserves_zf_l OQ ZC small) (k.map κ) l → ∀ r,
      Fn0_d (k.map w) (k.map w) r →
      (Formula.satisfies (⟨fun i => [k.map w,k.map a,r].get i,fun _ => k.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ φ := by
  exact accepted_positive_query_with_checks
    CM O gen OQ gb e ec oκ size small sub hb hp φ closed sign
      force nameτ xf rows (fun k l _ base factor => absolute k l base factor)

include CM O gen OQ gb e ec in
theorem accepted_positive_query_in_same_ambient
    (oκ : M.IsOrdinal κ) (size : M.CardinalLessOrEqual IC P κ)
    (small : Generic_d M Q T Q Gsmall) (sub : E.MemberSubset H (e.map Q))
    {β p : M.Domain} (hb : Gsmall β) (hp : Gsmall p)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (sign : Bool)
    (force : Formula.satisfies (⟨fun i => [Q,T,w,a,β,τ,p].get i,fun _ => β⟩ : Env M 7)
      (signedQueryForce_m φ sign))
    (nameτ : Name_d M Q τ)
    (xf : Fn0_d (e.map w) (e.map w) x)
    (rows : ∀ i j, M.mem i w → M.mem j w →
      (Rd_entry_d (e.map i) (e.map j) x → ∃ p, Gsmall p ∧ Nentry_d Q T Q β τ i j p))
    (absolute : ∀ (k : CheckedMap M L) (l : CheckedMap L E),
      (∀ a, l.map (k.map a)=e.map a) → ∀ r,
      Fn0_d (k.map w) (k.map w) r →
      (Formula.satisfies (⟨fun i => [k.map w,k.map a,r].get i,fun _ => k.map w⟩ : Env L 3) φ ↔
        Formula.satisfies (⟨fun i => [e.map w,e.map a,l.map r].get i,fun _ => e.map w⟩ : Env E 3) φ)) :
    if sign then Formula.satisfies (⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ : Env E 3) φ
      else ¬ Formula.satisfies ⟨fun i => [e.map w,e.map a,x].get i,fun _ => e.map w⟩ φ := by
  exact accepted_positive_query_with_quotient CM O gen OQ gb e ec oκ size small sub hb hp φ closed sign
    force nameτ xf rows (fun k l base _ => absolute k l base)

#print axioms accepted_positive_query_with_checks
#print axioms accepted_positive_query_with_quotient
#print axioms accepted_positive_query_in_same_ambient
end Factor


end UltimateL.HODSeat.UBScaleSource
