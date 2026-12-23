import UltimateL_WoodinGHLabelTree
import UltimateL_WoodinGHSectionOrder
import UltimateL_WoodinGHRankAlphabet
import UltimateL_WoodinGHWeakPartition

/-! # Reading a branch of the complement from a correct assignment

Adjacent labels use the actual section as the large test for descent.
Agreement under restriction holds for the padded representatives
themselves, so separate quotient charts give the same prefix. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω P κ Q T F x l A R a p t I C H : M.Domain}
  (hw : M.IsOmega ω) (wk : M.mem ω κ) (ok : M.IsOrdinal κ)
  (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)
  (alpha : GhAlphabet Z ω P κ F p) (car : GhCarrier (M := M) ω P Q T l x A)
  (kb : GhKB (M := M) ω A R) (good : GhCorrect (M := M) ω κ A R a)

set_predicate GhEncoding / ghEncoding_m (ω P κ F p l x A a t) in M using Z, Z.1 :=
  ⟪Fn0_d(l,p,t) ∧ ∀ i y, rd_entry0_sat_l(i,y,t) ↔ i ∈ l ∧ GhDigit(ω,P,κ,F,x,A,a,i,y)⟫

variable (enc : GhEncoding (M := M) ω P κ F p l x A a t)
  (xf : Fn0_d l ω x) (lw : M.MemberSubset l ω) (ol : M.IsOrdinal l)

include Z in
theorem gh_encoding_unique {u : M.Domain} (left : GhEncoding (M := M) ω P κ F p l x A a t)
    (right : GhEncoding (M := M) ω P κ F p l x A a u) : t = u :=
  (fn0_function_l K left.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l K right.1).1.1
    (fun i y => (left.2 i y).trans (right.2 i y).symm)

include Z enc in
theorem gh_encoding_restrict {s n B b u : M.Domain} (nl : M.MemberSubset n l)
    (sx : M.MemberSubset s x) (same : ∀ i, M.mem i n → ∀ v, Fn0_d i P v → (M.mem v A ↔ M.mem v B))
    (values : ∀ v, M.mem v B → ∀ r, Rd_entry_d v r a ↔ Rd_entry_d v r b)
    (small : GhEncoding (M := M) ω P κ F p n s B b u) : M.MemberSubset u t := by
  intro d du
  obtain ⟨i,hi,y,_,dy⟩ := small.1.1 d du
  obtain ⟨_,w,U,f,wf,ws,wu,pad,h⟩ := (small.2 i y).mp ⟨d,dy,du⟩
  have pf : GhPad ω i P A a f := by
    intro v vf r
    rw [pad v vf r,same i hi v vf]
    exact or_congr (and_congr_right (fun vb => (values v vb r).symm)) Iff.rfl
  obtain ⟨e,ey,et⟩ := (enc.2 i y).mpr ⟨nl i hi,w,U,f,wf,fun z hz => sx z (ws z hz),wu,pf,h⟩
  exact kpair_unique_l M Z.1 ey dy ▸ et

include Z tab enc xf in
theorem gh_encoding_at {s n U y : M.Domain} (sf : Fn0_d n ω s) (sx : M.MemberSubset s x)
    (su : Rd_entry_d s U F) (ny : Rd_entry_d n y t) :
    ∃ f, GhPad (M := M) ω n P A a f ∧ GhLabel n P κ U f y := by
  obtain ⟨_,v,V,f,vf,vx,vV,h⟩ := (enc.2 n y).mp ny
  obtain rfl := ((ds_restrict_iff_l J (fn0_function_l K sf) (fn0_function_l K xf).1).mpr sx).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K vf) (fn0_function_l K xf).1).mpr vx)
  obtain rfl := (fn0_function_l K tab).1.2 _ _ _ su vV
  exact ⟨f,h⟩

include hw ok tab car kb good enc xf lw ol in
theorem gh_encoding_run (space : Fseq_space_d J ω Q H) (tree : Tree_d H T) :
    GhLabelRun (M := M) ω P κ Q T F x t := by
  intro n m s u U V y z suc sf sx uf ux su uv ny mz active
  obtain ⟨f,pf,fy⟩ := gh_encoding_at Z tab enc xf sf sx su ny
  obtain ⟨g,pg,gz⟩ := gh_encoding_at Z tab enc xf uf ux uv mz
  obtain ⟨E,ev,h⟩ := active
  refine ⟨f,g,E,fy,gz,ev,?_⟩
  intro v ve
  obtain ⟨vf,q,qt,qf,zip⟩ := h v ve
  have ml := (enc.1.bound_l mz).1
  obtain ⟨r,rf,rv,edge⟩ := gh_carrier_edge Z hw space tree car kb (lw m ml) ml ol suc uf ux vf qt qf zip
  obtain ⟨va,ra,_⟩ := (gh_kb_read Z kb).mp edge
  obtain ⟨c,ck,rc⟩ := good.1.2.1 r ra
  obtain ⟨d,dk,vd⟩ := good.1.2.1 v va
  obtain ⟨e,ec,lt⟩ := good.2.1 r c rc
  exact ⟨r,rf,rv,c,ck,d,dk,(pf r rf c).mpr (.inl ⟨ra,rc⟩),(pg v vf d).mpr (.inl ⟨va,vd⟩),
    (ok.mem ck).transitive e ec d (lt v d vd edge)⟩

set_predicate GhEncoder / ghEncoder_m (ω P κ F p l x A X f) in M using Z, Z.1 :=
  ⟪∀ d, d ∈ f ↔ ∃ a ∈ X, ∃ t, kpair0_sat_l(d,a,t) ∧ GhEncoding(ω,P,κ,F,p,l,x,A,a,t)⟫

include Z in
theorem gh_encoder_read {X f : M.Domain} (code : GhEncoder (M := M) ω P κ F p l x A X f) :
    Rd_entry_d a t f ↔ M.mem a X ∧ GhEncoding (M := M) ω P κ F p l x A a t := by
  constructor
  · rintro ⟨d,dt,df⟩
    obtain ⟨b,bx,u,du,h⟩ := (code d).mp df
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M dt du
    exact ⟨bx,h⟩
  · rintro ⟨ax,h⟩
    obtain ⟨d,dt⟩ := J.total a t
    exact ⟨d,dt,(code d).mpr ⟨a,ax,t,dt,h⟩⟩

include wk index tab alpha xf lw ol in
theorem gh_encoder {X Y : M.Domain} (src : GhCorrectSpace (M := M) ω κ A R X)
    (target : Rq_words_d l p Y) :
    ∃ f, Fn0_d X Y f ∧ GhEncoder (M := M) ω P κ F p l x A X f := by
  obtainₛ (point) f,ff,read := ⟪a ∈ X ↦ t ∈ Y | GhEncoding(ω,P,κ,F,p,l,x,A,a,t)⟫ using J
  case value =>
    intro a ax
    obtain ⟨t,tf,h⟩ := gh_encode_word Z wk index tab alpha xf lw ol ((src a).mp ax).1
    exact ⟨t,(target t).mpr tf,⟨tf,h⟩,fun _ => gh_encoding_unique Z ⟨tf,h⟩⟩
  refine ⟨f,fn0_of_function_l K ff,fun d => ⟨?_,?_⟩⟩
  · intro df
    obtain ⟨a,ax,t,_,dt⟩ := (fn0_of_function_l K ff).1 d df
    exact ⟨a,ax,t,dt,((read a t).mp ⟨d,dt,df⟩).2⟩
  · rintro ⟨a,ax,t,dt,h⟩
    obtain ⟨e,et,ef⟩ := (read a t).mpr ⟨ax,h⟩
    exact kpair_unique_l M Z.1 et dt ▸ ef

#print axioms gh_encoding_unique
#print axioms gh_encoding_restrict
#print axioms gh_encoding_at
#print axioms gh_encoding_run
#print axioms gh_encoder_read
#print axioms gh_encoder
end UltimateL.Intro.RankMarker
