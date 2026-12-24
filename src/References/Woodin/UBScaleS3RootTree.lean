import UBScaleFiniteQuerySuite
import YesMetaZFC.Model.Forcing.Order.QueryContext
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! A direct fixed seven-slot relative-root filter, adapted from the
native QueryAttempt/QueryTree/QueryContext constructors in YesMetaZFC.
Unlike the four-slot sharp root, its fixed predicate is literally the
signed scale forcing query. No full ZFC certificate on X is required
to construct a tree or decode its branch. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}
private theoremₛ s3_signed_rel_l {M : Structure.{u}} {d} (φ : Formula 1 7) 
    (hc : φ.FreeClosed) (ρ : Env M d) (X : Term d) (v : Fin 7 → Term d) :
    Formula.satisfies ρ (lr_rel_m (φ) X v) ↔
      Lr_env_d (X.eval ρ) (fun _ => X.eval ρ) (φ) (fun i => (v i).eval ρ) :=
  lr_rel_anchor_sat_l ⟨φ, hc⟩ ρ X v

section
variable {M : Structure.{u}} (φ : Formula 1 7) (hc : φ.FreeClosed)


set_predicate s3_check_native_d / s3_check_m (X Q T ω a b τ p) in M using φ, hc satisfies s3_check_shape_l :=
  ⟪s3_signed_rel_l(X, rowₛ[Q, T, ω, a, b, τ, p])⟫

end

theoremₛ s3_check_delta_l {n} (φ : Formula 1 7) (X Q T ω a b τ p : Term n) :
    (s3_check_m φ X Q T ω a b τ p).IsDelta0 := lr_rel_delta_l ..

@[simp] theoremₛ s3_check_closed_l {n} {φ : Formula 1 7} (hc : φ.FreeClosed) (X Q T ω a b τ p : Term n)
    (hX : X.freeSupport = []) (hQ : Q.freeSupport = []) (hT : T.freeSupport = []) 
    (hw : ω.freeSupport = []) (ha : a.freeSupport = []) (hb : b.freeSupport = []) (hτ : τ.freeSupport = []) (hp : p.freeSupport = []) :
    (s3_check_m φ X Q T ω a b τ p).FreeClosed :=
  lr_rel_closed_l _ hc _ _ hX
    (Fin.cases hQ (Fin.cases hT (Fin.cases hw (Fin.cases ha (Fin.cases hb (Fin.cases hτ (Fin.cases hp (fun i => i.elim0))))))))

noncomputable def S3_check_d {M : Structure.{u}} (φ : Formula 1 7) (X Q T ω a b τ p : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i => [X,Q,T,ω,a,b,τ,p].get i,fun _ => X⟩ : Env M 8)
    (s3_check_m φ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7))

theoremₛ s3_check_sat_l {M : Structure.{u}} {n} {φ : Formula 1 7} (hc : φ.FreeClosed)
    (ρ : Env M n) (X Q T ω a b τ p : Term n) :
    Formula.satisfies ρ (s3_check_m φ X Q T ω a b τ p) ↔
      S3_check_d φ (X.eval ρ) (Q.eval ρ) (T.eval ρ) (ω.eval ρ) (a.eval ρ) (b.eval ρ) (τ.eval ρ) (p.eval ρ) :=
  lr_rel_arguments_l _ hc _ _ _ _ _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))))

noncomputable def S3_at_d (φ : Formula 1 7) (X Q T ω a n e f v w : M.Domain) : Prop :=
  ∀ o i j p b τ, M.mem o n → M.mem i n → M.mem j n → (∀ y, ¬ M.mem y o) →
    Rd_entry_d o i v → Rd_entry_d o j w → Rd_entry_d i b e → Rd_entry_d j τ e → Rd_entry_d o p f →
      S3_check_d φ X Q T ω a b τ p

section
variable {M : YesMetaZFC.SetTheory.Structure} (φ : Formula 1 7) (hc : φ.FreeClosed)

set_predicate s3_at_native_d / s3_at_m (X Q T ω a n e f v w) in M using φ, hc satisfies s3_at_shape_l :=
  ⟪∀ o i j p b τ, o ∈ n → i ∈ n → j ∈ n → Formula.satisfies_isEmpty_iff(o) →
    rd_entry0_sat_l(o, i, v) → rd_entry0_sat_l(o, j, w) →
    rd_entry0_sat_l(i, b, e) → rd_entry0_sat_l(j, τ, e) → rd_entry0_sat_l(o, p, f) →
      s3_check_sat_l(X, Q, T, ω, a, b, τ, p)⟫

end

@[simp] theoremₛ s3_at_closed_l {d} {φ : Formula 1 7} (hc : φ.FreeClosed) (X Q T ω a n e f v w : Term d)
    (hX : X.freeSupport = []) (hQ : Q.freeSupport = []) (hT : T.freeSupport = []) 
    (hw : ω.freeSupport = []) (ha : a.freeSupport = []) (hn : n.freeSupport = []) (he : e.freeSupport = [])
    (hf : f.freeSupport = []) (hv : v.freeSupport = []) (hx : w.freeSupport = []) :
    (s3_at_m φ X Q T ω a n e f v w).FreeClosed := by
  simp -implicitDefEqProofs [s3_at_m,Definitional.Formula.FreeClosed,hX,hQ,hT,hw,ha,hn,he,hf,hv,hx,hc]

theoremₛ s3_at_sat_l (hE : Extensional M) {d} {φ : Formula 1 7} (hc : φ.FreeClosed)
    (ρ : Env M d) (X Q T ω a n e f v w : Term d) :
    Formula.satisfies ρ (s3_at_m φ X Q T ω a n e f v w) ↔
      S3_at_d φ (X.eval ρ) (Q.eval ρ) (T.eval ρ) (ω.eval ρ) (a.eval ρ)
        (n.eval ρ) (e.eval ρ) (f.eval ρ) (v.eval ρ) (w.eval ρ) := by
  simp only [s3_at_m,S3_at_d,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_isEmpty_iff,rd_entry0_sat_l hE,s3_check_sat_l hc,Definitional.Term.eval_weaken]
  rfl

theoremₛ S3_at_d.prefix_l {φ : Formula 1 7} {X Q T ω a n m e f v w e' f' v' w' : M.Domain}
    (h : S3_at_d φ X Q T ω a m e f v w) (sub : M.MemberSubset n m)
    (ee : M.MemberSubset e' e) (ff : M.MemberSubset f' f) (vv : M.MemberSubset v' v) (ww : M.MemberSubset w' w) :
    S3_at_d φ X Q T ω a n e' f' v' w' := by
  have move {A B i y : M.Domain} (sub : M.MemberSubset A B) (iy : Rd_entry_d i y A) : Rd_entry_d i y B :=
    iy.elim fun p hp => ⟨p,hp.1,sub p hp.2⟩
  exact fun o i j p b τ ho hi hj empty oi oj ib jτ op => h o i j p b τ
    (sub o ho) (sub i hi) (sub j hj) empty (move vv oi) (move ww oj) (move ee ib) (move ee jτ) (move ff op)

/-- 根所需的三个位置具有同一内部自然数上界，故有限检查恢复整枝的根断言。 -/
theoremₛ s3_branch_l (hZF : M.Models ZF) {φ : Formula 1 7} {X Q T ω a e f v w : M.Domain}
    (hw : M.IsOmega ω)
    (prefixes : ∀ n, M.mem n ω → ∃ e' f' v' w', S3_at_d φ X Q T ω a n e' f' v' w' ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) e' e n ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) f' f n ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) v' v n ∧ M.IsRestrictionOf (kp_pair_l (ZF.modelsKP hZF)) w' w n) :
    S3_at_d φ X Q T ω a ω e f v w := by
  intro o i j p b τ ho hi hj empty oi oj ib jτ op
  obtain_dep ⟨k,hk,ok,ik⟩ := at_upper_l hZF hw ho hi
  obtain_dep ⟨n,hn,kn,jn⟩ := at_upper_l hZF hw hk hj
  have nt := (hw.members_areOrdinals (ZF.modelsKP hZF) n hn).transitive
  have on := nt k kn o ok
  have hin := nt k kn i ik
  obtain_dep ⟨_,_,_,_,check,ce,cf,cv,cw⟩ := prefixes n hn
  exact check o i j p b τ on hin jn empty ((cv.2 o i).mpr ⟨on,oi⟩) ((cw.2 o j).mpr ⟨on,oj⟩)
    ((ce.2 i b).mpr ⟨hin,ib⟩) ((ce.2 j τ).mpr ⟨jn,jτ⟩) ((cf.2 o p).mpr ⟨on,op⟩)



variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
noncomputable def S3_word_d (φ : Formula 1 7) (X Q T ω a₀ Y de df a b c d l r dx dh q : M.Domain) : Prop :=
  ∃ n x h t z s u v w e f, M.mem n ω ∧ Fn0_d n Y q ∧ Nr_cols_d hZF a b c d l r dx dh q x h t z s u v w ∧
    Fseq_recode_d I de s e ∧ Fseq_recode_d I df s f ∧ S3_at_d φ X Q T ω a₀ n e f v w

section
variable {M : YesMetaZFC.SetTheory.Structure} (φ : Formula 1 7) (hc : φ.FreeClosed) (hZF : M.Models ZF)

set_predicate s3_word_native_d / s3_word_m (X Q T ω a₀ Y de df a b c d l r dx dh q) in M using φ, hc, hZF, (kp_pair_l (ZF.modelsKP hZF)) satisfies s3_word_shape_l :=
  ⟪∃ n x h t z s u v w e f, n ∈ ω ∧ fn0_sat_l(n, Y, q) ∧
    nr_cols_sat_l(a, b, c, d, l, r, dx, dh, q, x, h, t, z, s, u, v, w) ∧
    fseq_recode_sat_l(de, s, e) ∧
    fseq_recode_sat_l(df, s, f) ∧
    s3_at_sat_l(X, Q, T, ω, a₀, n, e, f, v, w)⟫

end

@[simp] theoremₛ s3_word_closed_l {m} {φ : Formula 1 7} (hc : φ.FreeClosed) 
    (X Q T ω a₀ Y de df a b c d l r dx dh q : Term m)
    (hX : X.freeSupport = []) (hQ : Q.freeSupport = []) (hT : T.freeSupport = []) 
    (hw : ω.freeSupport = []) (ha₀ : a₀.freeSupport = []) (hY : Y.freeSupport = [])
    (hde : de.freeSupport = []) (hdf : df.freeSupport = []) (ha : a.freeSupport = []) (hb : b.freeSupport = [])
    (hc' : c.freeSupport = []) (hd : d.freeSupport = []) (hl : l.freeSupport = []) (hr : r.freeSupport = [])
    (hx : dx.freeSupport = []) (hh : dh.freeSupport = []) (hq : q.freeSupport = []) :
    (s3_word_m φ X Q T ω a₀ Y de df a b c d l r dx dh q).FreeClosed := by
  simp -implicitDefEqProofs [s3_word_m,Definitional.Formula.FreeClosed,hc,hX,hQ,hT,hw,ha₀,hY,hde,hdf,ha,hb,hc',hd,hl,hr,hx,hh,hq]

theoremₛ s3_word_sat_l {m} {φ : Formula 1 7} (hc : φ.FreeClosed) (ρ : Env M m)
    (X Q T ω a₀ Y de df a b c d l r dx dh q : Term m) :
    Formula.satisfies ρ (s3_word_m φ X Q T ω a₀ Y de df a b c d l r dx dh q) ↔
      S3_word_d hZF φ (X.eval ρ) (Q.eval ρ) (T.eval ρ) (ω.eval ρ) (a₀.eval ρ) (Y.eval ρ)
        (de.eval ρ) (df.eval ρ) (a.eval ρ) (b.eval ρ) (c.eval ρ) (d.eval ρ) (l.eval ρ) (r.eval ρ) (dx.eval ρ) (dh.eval ρ) (q.eval ρ) := by
  simp only [s3_word_m,S3_word_d,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    fn0_sat_l hZF.1,nr_cols_sat_l hZF,fseq_recode_sat_l I,s3_at_sat_l hZF.1 hc,Definitional.Term.eval_weaken]
  rfl

structure S3_tree_d (φ : Formula 1 7) 
    {ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S : M.Domain}
    (base : Nr_tree_d hZF ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S) (a₀ S' : M.Domain) : Prop where
  tree : Tree_d F S'
  nodes : ∀ q, M.mem q S' ↔ M.mem q S ∧ S3_word_d hZF φ X Q T ω a₀ Y de df a b c d l r dx dh q

theoremₛ s3_tree_l {φ : Formula 1 7} (hc : φ.FreeClosed)
    {ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S : M.Domain}
    (base : Nr_tree_d hZF ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S) (a₀ : M.Domain) :
    ∃ S', S3_tree_d hZF φ base a₀ S' := by
  obtainₛ S', nodes := ⟪q ∈ S |
    s3_word_native_d[φ] (X, Q, T, ω, a₀, Y, de, df, a, b, c, d, l, r, dx, dh, q)⟫
  refine ⟨S',⟨⟨fun q hq => base.tree.1 q ((nodes q).mp hq).1,?_⟩,nodes⟩⟩
  intro q hq q' hq' sub
  obtain_dep ⟨old,m,x,h,t,z,s,u,v,w,e,f,_,fq,cols,se,sf,check⟩ := (nodes q).mp hq
  have fq := fn0_function_l (ZF.modelsKP hZF) fq
  obtain_dep ⟨n,hn,fq'⟩ := (base.sequences q').mp hq'
  obtain_dep ⟨x',h',t',z',s',u',v',w',cols'⟩ := base.letters.columns_l hZF fq'
  obtain_dep ⟨_,_,fs',_,_,_⟩ := cols'.functions_l hZF base.letters fq'
  obtain_dep ⟨_,ss,_,vv,ww⟩ := cols'.mono_l hZF cols sub
  obtain_dep ⟨e',_,se'⟩ := ZF.fseq_compose_l I hZF base.enumeration fs'
  obtain_dep ⟨f',_,sf'⟩ := ZF.fseq_compose_l I hZF base.conditions fs'
  have bound : M.MemberSubset n m := by
    intro i hi
    obtain_dep ⟨y,_,p,pair,hp⟩ := fq'.2.2 i hi
    exact fq.input_mem_of_pairMember ⟨p,pair,sub p hp⟩
  exact (nodes q').mpr ⟨by balance [base.tree.2] ,n,x',h',t',z',s',u',v',w',e',f',hn,
    by balance [fn0_of_function_l] ,cols',se',sf',
    by balance [check.prefix_l, se'.mono_l, sf'.mono_l]⟩



theoremₛ S3_tree_d.branch_l {φ : Formula 1 7} 
    {ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S a₀ S' q x h t z s u v w e f : M.Domain}
    {base : Nr_tree_d hZF ω X Q T A F₀ A₀ de df Z W H a b c d l r Y dx dh F S}
    (tree : S3_tree_d hZF φ base a₀ S') (hw : M.IsOmega ω)
    (fq : M.IsSetFunctionFromTo I q ω Y) (cols : Nr_cols_d hZF a b c d l r dx dh q x h t z s u v w)
    (se : Fseq_recode_d I de s e) (sf : Fseq_recode_d I df s f) :
    Branch_d F S' q ↔ Branch_d F S q ∧ S3_at_d φ X Q T ω a₀ ω e f v w := by
  obtain_dep ⟨_,_,fs,_,fv,fw⟩ := cols.functions_l hZF base.letters fq
  have fe := se.function_l I hZF base.enumeration fs
  have ff := sf.function_l I hZF base.conditions fs
  constructor
  · intro branch
    refine ⟨fun q₀ hq₀ sub => ((tree.nodes q₀).mp (branch q₀ hq₀ sub)).1,?_⟩
    apply s3_branch_l hZF hw
    intro n hn
    obtain_dep ⟨q₀,fq₀,cut,_⟩ := ds_prefix_l I hZF hw fq hn
    have sub := (ds_restrict_iff_l I fq₀ fq.1).mp cut
    obtain_dep ⟨_,m,x₀,h₀,t₀,z₀,s₀,u₀,v₀,w₀,e₀,f₀,_,typed,cols₀,se₀,sf₀,check⟩ :=
      (tree.nodes q₀).mp (branch q₀ ((base.sequences q₀).mpr ⟨n,hn,fq₀⟩) sub)
    have eq := typed.domain_eq_l hZF.1 (fn0_of_function_l (ZF.modelsKP hZF) fq₀)
    subst m
    obtain_dep ⟨_,_,fs₀,_,fv₀,fw₀⟩ := cols₀.functions_l hZF base.letters fq₀
    have fe₀ := se₀.function_l I hZF base.enumeration fs₀
    have ff₀ := sf₀.function_l I hZF base.conditions fs₀
    obtain_dep ⟨_,ss,_,vv,ww⟩ := cols₀.mono_l hZF cols sub
    exact_pack ⟨e₀,f₀,v₀,w₀,check,(ds_restrict_iff_l I fe₀ fe.1).mpr (se₀.mono_l I se ss),
      (ds_restrict_iff_l I ff₀ ff.1).mpr (sf₀.mono_l I sf ss),
      (ds_restrict_iff_l I fv₀ fv.1).mpr vv,(ds_restrict_iff_l I fw₀ fw.1).mpr ww⟩
  · rintro ⟨branch,check⟩ q₀ hq₀ sub
    obtain_dep ⟨n,hn,fq₀⟩ := (base.sequences q₀).mp hq₀
    obtain_dep ⟨x₀,h₀,t₀,z₀,s₀,u₀,v₀,w₀,cols₀⟩ := base.letters.columns_l hZF fq₀
    obtain_dep ⟨_,_,fs₀,_,_,_⟩ := cols₀.functions_l hZF base.letters fq₀
    obtain_dep ⟨e₀,_,se₀⟩ := ZF.fseq_compose_l I hZF base.enumeration fs₀
    obtain_dep ⟨f₀,_,sf₀⟩ := ZF.fseq_compose_l I hZF base.conditions fs₀
    obtain_dep ⟨_,ss,_,vv,ww⟩ := cols₀.mono_l hZF cols sub
    have bound : M.MemberSubset n ω := by
      intro i hi
      obtain_dep ⟨y,_,p,pair,hp⟩ := fq₀.2.2 i hi
      exact fq.input_mem_of_pairMember ⟨p,pair,sub p hp⟩
    exact (tree.nodes q₀).mpr ⟨branch q₀ hq₀ sub,n,x₀,h₀,t₀,z₀,s₀,u₀,v₀,w₀,e₀,f₀,hn,
      by balance [fn0_of_function_l] ,cols₀,se₀,sf₀,
      by balance [check.prefix_l, se₀.mono_l, sf₀.mono_l]⟩



#print axioms s3_tree_l
#print axioms S3_tree_d.branch_l
end UltimateL.HODSeat.UBScaleSource

