import UltimateL_WoodinGHMartinWordLanes
import UltimateL_WoodinGHMartinNormRank

/-! Binary amalgamation of actual strategy codes along the finite-word
lanes of the first-exit partition. The mixed real literally represents
both input codes on their corresponding routed real arguments. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSLabel / ghMSLabel_m (e α s d) in M :=
  ⟪∃ i, rd_entry0_sat_l(s,i,e) ∧ rd_entry0_sat_l(i,d,α)⟫

set_predicate GhMSMixedWord / ghMSMixedWord_m (D L P e α β t d) in M :=
  ⟪(t ∈ D ∧ GhMSLabel(e,α,t,d)) ∨ (∃ s, rd_entry0_sat_l(s,t,L) ∧ GhMSLabel(e,α,s,d)) ∨
    ∃ s, rd_entry0_sat_l(s,t,P) ∧ GhMSLabel(e,β,s,d)⟫

set_predicate GhMSAmalgam / ghMSAmalgam_m (w D L P e α β τ) in M :=
  ⟪∀ i ∈ w, ∀ d, rd_entry0_sat_l(i,d,τ) ↔ ∃ t, rd_entry0_sat_l(t,i,e) ∧ GhMSMixedWord(D,L,P,e,α,β,t,d)⟫

variable {w I R D U e L P α β : M.Domain} (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (num : M.IsSetBijectionFromTo J e I w)
    (out : ∀ s, M.mem s U ↔ M.mem s I ∧ ¬ M.mem s D)
    (left : M.IsSetInjectionFromTo J L U U) (right : M.IsSetInjectionFromTo J P U U)
    (disj : ∀ s u t, Rd_entry_d s t L → ¬ Rd_entry_d u t P)
    (cover : ∀ t, M.mem t U → ∃ s, M.mem s U ∧ (Rd_entry_d s t L ∨ Rd_entry_d s t P))
    (af : Fn0_d w w α) (bf : Fn0_d w w β)

include num in
private theorem ms_label_value {s a : M.Domain} (sf : M.mem s I) (f : Fn0_d w w a) :
    ∃ d, M.mem d w ∧ GhMSLabel (M:=M) e a s d := by
  obtain ⟨i,iw,si⟩ := num.1.1.2.2 s sf
  obtain ⟨d,dw,id'⟩ := f.2.1 i iw
  exact ⟨d,dw,i,si,id'⟩

include num in
private theorem ms_label_unique {s a d d' : M.Domain} (f : Fn0_d w w a)
    (u : GhMSLabel (M:=M) e a s d) (v : GhMSLabel (M:=M) e a s d') : d=d' := by
  obtain ⟨i,si,id'⟩ := u
  obtain ⟨j,sj,jd⟩ := v
  obtain rfl := num.1.1.1.2 _ _ _ si sj
  exact (fn0_function_l K f).1.2 _ _ _ id' jd

include num out left right disj cover af bf in
theorem gh_martin_amalgamate_codes :
    ∃ τ, Fn0_d w w τ ∧ GhMSAmalgam (M:=M) w D L P e α β τ := by
  obtainₛ (point) τ,tf,tr := ⟪i ∈ w ↦ d ∈ w | ∃ t, rd_entry0_sat_l(t,i,e) ∧ GhMSMixedWord(D,L,P,e,α,β,t,d)⟫ using J
  case value =>
    intro i iw
    obtain ⟨t,ti,et⟩ := num.2 i iw
    have rel (d) : (∃ s, Rd_entry_d s i e ∧ GhMSMixedWord (M:=M) D L P e α β s d) ↔
        GhMSMixedWord (M:=M) D L P e α β t d :=
      ⟨fun ⟨s,es,read⟩ => num.1.2 s t i es et ▸ read,fun read => ⟨t,et,read⟩⟩
    by_cases td : M.mem t D
    · obtain ⟨d,dw,rd⟩ := ms_label_value Z num ti af
      refine ⟨d,dw,(rel d).mpr (.inl ⟨td,rd⟩),?_⟩
      intro b h
      rcases (rel b).mp h with h|⟨s,st,_⟩|⟨s,st,_⟩
      · exact ms_label_unique Z num af rd h.2
      · exact (((out t).mp (left.1.output_mem_of_pairMember st)).2 td).elim
      · exact (((out t).mp (right.1.output_mem_of_pairMember st)).2 td).elim
    · obtain ⟨s,su,st|st⟩ := cover t ((out t).mpr ⟨ti,td⟩)
      · obtain ⟨d,dw,rd⟩ := ms_label_value Z num ((out s).mp su).1 af
        refine ⟨d,dw,(rel d).mpr (.inr (.inl ⟨s,st,rd⟩)),?_⟩
        intro b h
        rcases (rel b).mp h with h|⟨u,ut,uu⟩|⟨u,ut,_⟩
        · exact (td h.1).elim
        · exact ms_label_unique Z num af rd (left.2 u s t ut st ▸ uu)
        · exact (disj s u t st ut).elim
      · obtain ⟨d,dw,rd⟩ := ms_label_value Z num ((out s).mp su).1 bf
        refine ⟨d,dw,(rel d).mpr (.inr (.inr ⟨s,st,rd⟩)),?_⟩
        intro b h
        rcases (rel b).mp h with h|⟨u,ut,_⟩|⟨u,ut,uu⟩
        · exact (td h.1).elim
        · exact (disj u s t ut st).elim
        · exact ms_label_unique Z num bf rd (right.2 u s t ut st ▸ uu)
  exact ⟨τ,fn0_of_function_l K tf,fun i iw d => (tr i d).trans (and_iff_right iw)⟩

include real fs num in
theorem gh_martin_eval_from_word_labels {a b x y v v' : M.Domain}
    (ar : M.mem a R) (xr : M.mem x R) (yr : M.mem y R) (vr : M.mem v R) (vr' : M.mem v' R)
    (xa : GhMSEval (M:=M) w e a x v) (yb : GhMSEval (M:=M) w e b y v')
    (matchWord : ∀ n s t, M.mem n w → Fn0_d n w s → Fn0_d n w t → M.MemberSubset s x → M.MemberSubset t y →
      ∀ d, GhMSLabel (M:=M) e a s d → GhMSLabel (M:=M) e b t d) : v=v' := by
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 v).mp vr)) (fn0_of_function_l K ((real.2 v').mp vr'))
  intro i iw
  obtain ⟨n,si,nw⟩ := real.1.1.2 i iw
  obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z real.1 ((real.2 x).mp xr) nw
  obtain ⟨t,tf,tc,_⟩ := ds_prefix_l J Z real.1 ((real.2 y).mp yr) nw
  have sx := (ds_restrict_iff_l J sf ((real.2 x).mp xr).1).mp sc
  have ty := (ds_restrict_iff_l J tf ((real.2 y).mp yr).1).mp tc
  obtain ⟨j,jw,sj⟩ := num.1.1.2.2 s ((fs s).mpr ⟨n,nw,sf⟩)
  obtain ⟨d,_,jd⟩ := ((real.2 a).mp ar).2.2 j jw
  obtain ⟨h,th,hd⟩ := matchWord n s t nw (fn0_of_function_l K sf) (fn0_of_function_l K tf) sx ty d ⟨j,sj,jd⟩
  exact ⟨d,xa i iw j d ⟨n,nw,si,s,fn0_of_function_l K sf,sx,sj⟩ jd,
    yb i iw h d ⟨n,nw,si,t,fn0_of_function_l K tf,ty,th⟩ hd⟩

variable {F Q z o G H o' τ : M.Domain}
    (tab : Fn0_d D Q F) (rows : ∀ s c, Rd_entry_d s c F → GhMartinRouteRow (M:=M) w D s c)
    (closed : ∀ p l u, M.mem p D → M.mem l w → Fn0_d l w u → M.MemberSubset u p → M.mem u D)
    (zw : M.mem z w)
    (am : GhMSAmalgam (M:=M) w D L P e α β τ)

include real fs num tab rows closed zw in
private theorem ms_amalgam_embeds_lane {a : M.Domain} (ar : M.mem a R)
    (gf : M.IsSetInjectionFromTo J G R R) (raw : ∀ x y, Rd_entry_d x y G → GhMartinTransport (M:=M) w D F o x y)
    (fixed : ∀ s d, M.mem s D → GhMSLabel (M:=M) e a s d → GhMSLabel (M:=M) e τ s d)
    (outside : ∀ s t d, ¬ M.mem s D → GhMSWordRoute Z w R z G s t →
      GhMSLabel (M:=M) e a s d → GhMSLabel (M:=M) e τ t d)
    {x y v v' : M.Domain} (xy : Rd_entry_d x y G) (vr : M.mem v R) (vr' : M.mem v' R)
    (xa : GhMSEval (M:=M) w e a x v) (yb : GhMSEval (M:=M) w e τ y v') : v=v' := by
  have xr := gf.1.input_mem_of_pairMember xy
  have yr := gf.1.output_mem_of_pairMember xy
  apply gh_martin_eval_from_word_labels Z real fs num ar xr yr vr vr' xa yb
  intro n s t nw sf tf sx ty d label
  by_cases sd : M.mem s D
  · have sy := gh_martin_fixes_neighbourhood Z real.1 (fn0_of_function_l K ((real.2 x).mp xr))
      (fn0_of_function_l K ((real.2 y).mp yr)) closed nw sf sd sx (raw x y xy)
    have yf := ((real.2 y).mp yr).1
    have eq := ((ds_restrict_iff_l J (fn0_function_l K sf) yf).mpr sy).eq Z.1
      ((ds_restrict_iff_l J (fn0_function_l K tf) yf).mpr ty)
    exact eq ▸ fixed s d sd label
  · exact outside s t d sd (gh_martin_word_route_on_run Z real tab rows closed zw gf raw nw sf tf xy sx ty sd) label

include real fs num out tab rows closed zw af bf am in
theorem gh_martin_binary_amalgamation
    (same : ∀ s d, M.mem s D → GhMSLabel (M:=M) e β s d → GhMSLabel (M:=M) e α s d)
    (gf : M.IsSetInjectionFromTo J G R R) (hf : M.IsSetInjectionFromTo J H R R)
    (gr : ∀ x y, Rd_entry_d x y G → GhMartinTransport (M:=M) w D F o x y)
    (hr : ∀ x y, Rd_entry_d x y H → GhMartinTransport (M:=M) w D F o' x y)
    (lr : ∀ s t, Rd_entry_d s t L ↔ M.mem s U ∧ GhMSWordRoute Z w R z G s t)
    (pr : ∀ s t, Rd_entry_d s t P ↔ M.mem s U ∧ GhMSWordRoute Z w R z H s t) :
    (∀ x y a b, Rd_entry_d x y G → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e α x a → GhMSEval (M:=M) w e τ y b → a=b) ∧
    (∀ x y a b, Rd_entry_d x y H → M.mem a R → M.mem b R →
      GhMSEval (M:=M) w e β x a → GhMSEval (M:=M) w e τ y b → a=b) := by
  have label t d (ti : M.mem t I) (pass : GhMSMixedWord (M:=M) D L P e α β t d) : GhMSLabel (M:=M) e τ t d := by
    obtain ⟨i,iw,ti'⟩ := num.1.1.2.2 t ti
    exact ⟨i,ti',(am i iw d).mpr ⟨t,ti',pass⟩⟩
  have memI {a s d} (h : GhMSLabel (M:=M) e a s d) : M.mem s I :=
    h.elim fun _ p => num.1.1.input_mem_of_pairMember p.1
  constructor
  · intro x y a b xy aa bb xa yb
    exact ms_amalgam_embeds_lane Z real fs num tab rows closed zw ((real.2 _).mpr (fn0_function_l K af)) gf gr
      (fun s d sd p => label s d (memI p) (.inl ⟨sd,p⟩))
      (fun s t d miss wr p => by
        have wr₀ := wr
        obtain ⟨n,nw,_,tf,_⟩ := wr₀
        exact label t d ((fs t).mpr ⟨n,nw,fn0_function_l K tf⟩) (.inr (.inl ⟨s,
          (lr s t).mpr ⟨(out s).mpr ⟨memI p,miss⟩,wr⟩,p⟩))) xy aa bb xa yb
  · intro x y a b xy aa bb xa yb
    exact ms_amalgam_embeds_lane Z real fs num tab rows closed zw ((real.2 _).mpr (fn0_function_l K bf)) hf hr
      (fun s d sd p => label s d (memI p) (.inl ⟨sd,same s d sd p⟩))
      (fun s t d miss wr p => by
        have wr₀ := wr
        obtain ⟨n,nw,_,tf,_⟩ := wr₀
        exact label t d ((fs t).mpr ⟨n,nw,fn0_function_l K tf⟩) (.inr (.inr ⟨s,
          (pr s t).mpr ⟨(out s).mpr ⟨memI p,miss⟩,wr⟩,p⟩))) xy aa bb xa yb

#print axioms gh_martin_amalgamate_codes
#print axioms gh_martin_eval_from_word_labels
#print axioms gh_martin_binary_amalgamation
end UltimateL.Intro.RankMarker
