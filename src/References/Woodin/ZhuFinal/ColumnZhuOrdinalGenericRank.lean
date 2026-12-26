import ColumnBoundFactorQuotient
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {M E:Structure.{0}} (Z:M.Models ZF) (ZE:E.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "KE" => ZF.modelsKP ZE
local_alias "JE" => kp_pair_l KE
set_option maxHeartbeats 5000000

/-- The actual old bodies of generic conditions, as a set in the
extension. Only finite directedness is required here; countable
completeness is obtained from the old invariant quotient, not assumed
for the generic filter. -/
structure ZhuGenericBodies (e:FullMap M E) (R P:M.Domain) (H:E.Domain):Prop where
  sub:E.MemberSubset H (e.map P)
  typed:∀p,M.mem p P→M.MemberSubset p R
  inhabited:∀p,E.mem (e.map p) H→∃x,M.mem x p
  meet:∀p q,E.mem (e.map p) H→E.mem (e.map q) H→
    ∃r,E.mem (e.map r) H∧M.MemberSubset r p∧M.MemberSubset r q

def ZhuGenericEq (e:FullMap M E) (H:E.Domain) (f g:M.Domain):Prop :=
  ∃p,E.mem (e.map p) H∧GroundEqOn f g p
def ZhuGenericLt (e:FullMap M E) (H:E.Domain) (f g:M.Domain):Prop :=
  ∃p,E.mem (e.map p) H∧GroundMemOn f g p

include Z in
theorem zhu_generic_eq_trans {e:FullMap M E} {R P:M.Domain} {H:E.Domain}
    (B:ZhuGenericBodies e R P H) {f g h:M.Domain} (gf:M.IsSetFunction J g)
    (fg:ZhuGenericEq e H f g) (gh:ZhuGenericEq e H g h):ZhuGenericEq e H f h:=by
  obtain ⟨p,pg,fp⟩:=fg
  obtain ⟨q,qg,hq⟩:=gh
  obtain ⟨r,rg,rp,rq⟩:=B.meet p q pg qg
  refine ⟨r,rg,fun x xr=>?_⟩
  obtain ⟨a,fa,ga⟩:=fp x (rp x xr)
  obtain ⟨b,gb,hb⟩:=hq x (rq x xr)
  exact ⟨a,fa,(gf.2 _ _ _ gb ga) ▸ hb⟩

theorem zhu_generic_eq_symm {e:FullMap M E} {H:E.Domain} {f g:M.Domain}
    (h:ZhuGenericEq e H f g):ZhuGenericEq e H g f:=by
  obtain ⟨p,pg,eq⟩:=h
  exact ⟨p,pg,fun x xp=>(eq x xp).elim fun a aa=>⟨a,aa.2,aa.1⟩⟩

include Z in
theorem zhu_generic_lt_change {e:FullMap M E} {R P:M.Domain} {H:E.Domain}
    (B:ZhuGenericBodies e R P H) {f g f' g':M.Domain}
    (ff:M.IsSetFunction J f) (gg:M.IsSetFunction J g)
    (lf:ZhuGenericEq e H f f') (rg:ZhuGenericEq e H g g')
    (fg:ZhuGenericLt e H f g):ZhuGenericLt e H f' g':=by
  obtain ⟨p,pg,fp⟩:=lf
  obtain ⟨q,qg,gq⟩:=rg
  obtain ⟨r,rr,cmp⟩:=fg
  obtain ⟨s,sg,sp,sq⟩:=B.meet p q pg qg
  obtain ⟨t,tg,ts,tr⟩:=B.meet s r sg rr
  refine ⟨t,tg,fun x xt=>?_⟩
  obtain ⟨a,fa,f'a⟩:=fp x (sp x (ts x xt))
  obtain ⟨b,gb,g'b⟩:=gq x (sq x (ts x xt))
  obtain ⟨u,v,fu,gv,uv⟩:=cmp x (tr x xt)
  exact ⟨a,b,f'a,g'b,(ff.2 _ _ _ fu fa) ▸ (gg.2 _ _ _ gv gb) ▸ uv⟩

include Z ZE in
/-- Zhu p.4 ordinal-factor step, in its exact set-bounded form.
Every old ordinal function has a generic-equivalent invariant one;
the latter's old rank table reads generic equality and comparison.
Consequently the ENTIRE generic ordinal quotient below this value
bound has precisely the same literal ground ordinal order and onto
rank function. No wellfoundedness of the generic ultrapower is used. -/
theorem zhu_generic_ordinal_rank (e:FullMap M E) {R P F I γ δ k:M.Domain} {H:E.Domain}
    (B:ZhuGenericBodies e R P H)
    (fi:∀f,M.mem f I→M.mem f F)
    (space:∀f,M.mem f F→M.IsSetFunctionFromTo J f R γ)
    (dk:M.IsOrdinal δ) (kf:M.IsSetFunctionFromTo J k I δ) (ko:M.IsSetSurjectiveOnto J k I δ)
    (cover:∀f,M.mem f F→∃h,M.mem h I∧ZhuGenericEq e H f h)
    (comp:∀f g a b,Rd_entry_d f a k→Rd_entry_d g b k→
      (a=b↔ZhuGenericEq e H f g)∧(M.mem a b↔ZhuGenericLt e H f g)):
    ∃Q,E.IsOrdinal (e.map δ)∧E.IsSetFunctionFromTo JE Q (e.map F) (e.map δ)∧
      E.IsSetSurjectiveOnto JE Q (e.map F) (e.map δ)∧
      (∀f a,Rd_entry_d f a k→Rd_entry_d (e.map f) (e.map a) Q)∧
      ∀f g a b,Rd_entry_d (e.map f) a Q→Rd_entry_d (e.map g) b Q→
        (a=b↔ZhuGenericEq e H f g)∧(E.mem a b↔ZhuGenericLt e H f g):=by
  let F':=e.map F
  let I':=e.map I
  let d':=e.map δ
  let k':=e.map k
  let R':=e.map R
  let P':=e.map P
  have ent (x y f:M.Domain):Rd_entry_d x y f↔Rd_entry_d (e.map x) (e.map y) (e.map f):=
    image_entry_iff_l e.map e.inj e.full (KP.exists_pair K) ZE.1 x y f
  have ord:E.IsOrdinal d':=image_ordinal_l e.map e.inj e.full Z.1
    (fun _=>KP.mem_minimal_exists_d KE) dk
  have eqRead (f h:M.Domain):ZhuGenericEq e H f h↔
      ∃p,E.mem p H∧∀x,E.mem x p→∃a,Rd_entry_d x a (e.map f)∧Rd_entry_d x a (e.map h):=by
    constructor
    · rintro ⟨p,pg,eq⟩
      refine ⟨e.map p,pg,fun x xp=>?_⟩
      obtain ⟨x0,x0p,rfl⟩:=(e.full p x).mp xp
      obtain ⟨a,fa,ha⟩:=eq x0 x0p
      exact ⟨e.map a,(ent x0 a f).mp fa,(ent x0 a h).mp ha⟩
    · rintro ⟨p,pg,eq⟩
      obtain ⟨p0,p0P,rfl⟩:=(e.full P p).mp (B.sub p pg)
      refine ⟨p0,pg,fun x xp=>?_⟩
      obtain ⟨a,fa,ha⟩:=eq (e.map x) (e.mem.mpr xp)
      obtain ⟨v,vp,ev⟩:=fa
      obtain ⟨v0,v0f,eqv⟩:=(e.full f v).mp ev
      obtain ⟨x0,a0,xv,xe,ae⟩:=image_kpair_pull_l K ZE.1 e.map e.inj e.full (eqv.symm ▸ vp)
      have xeq:x0=x:=e.inj xe
      subst x0
      exact ⟨a0,⟨v0,xv,v0f⟩,(ent x a0 h).mpr (ae.symm ▸ ha)⟩
  obtainₛ (point) Q,qf,read := ⟪f ∈ F' ↦ a ∈ d' | ∃ h ∈ I',rd_entry0_sat_l(h,a,k') ∧
      ∃ p ∈ H,∀ x ∈ p,∃ b,rd_entry0_sat_l(x,b,f)∧rd_entry0_sat_l(x,b,h)⟫ using JE
  case value =>
    intro f ff
    obtain ⟨f0,f0F,rfl⟩:=(e.full F f).mp ff
    obtain ⟨h,hi,eq⟩:=cover f0 f0F
    obtain ⟨a,ad,ha⟩:=kf.2.2 h hi
    refine ⟨e.map a,e.mem.mpr ad,⟨e.map h,e.mem.mpr hi,(ent h a k).mp ha,(eqRead f0 h).mp eq⟩,?_⟩
    rintro b ⟨h',hi',hb,f'h'⟩
    obtain ⟨h0,h0I,rfl⟩:=(e.full I h').mp hi'
    have ek:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
    obtain ⟨b0,b0d,rfl⟩:=(e.full δ b).mp (ek.output_mem_of_pairMember hb)
    have eq':ZhuGenericEq e H h h0:=zhu_generic_eq_trans Z B (space f0 f0F).1
      (zhu_generic_eq_symm eq) ((eqRead f0 h0).mpr f'h')
    exact congrArg e.map ((comp h h0 a b0 ha ((ent h0 b0 k).mpr hb)).1.mpr eq')
  have literal f a (fa:Rd_entry_d f a k):Rd_entry_d (e.map f) (e.map a) Q:=by
    have fI:=kf.input_mem_of_pairMember fa
    have fF:=fi f fI
    obtain ⟨h,hi,fh⟩:=cover f fF
    obtain ⟨p,pg,eq⟩:=fh
    have pP: M.mem p P:=e.mem.mp (B.sub (e.map p) pg)
    have fρ:=space f fF
    have self:ZhuGenericEq e H f f:=⟨p,pg,fun x xp=>by
      obtain ⟨u,_,fu⟩:=fρ.2.2 x (B.typed p pP x xp)
      exact ⟨u,fu,fu⟩⟩
    exact (read _ _).mpr ⟨e.mem.mpr fF,e.map f,e.mem.mpr fI,(ent f a k).mp fa,(eqRead f f).mp self⟩
  refine ⟨Q,ord,qf,?_,literal,?_⟩
  · intro a ad
    obtain ⟨a0,a0d,rfl⟩:=(e.full δ a).mp ad
    obtain ⟨f,fI,fa⟩:=ko a0 a0d
    exact ⟨e.map f,e.mem.mpr (fi f fI),literal f a0 fa⟩
  · intro f g a b fa gb
    obtain ⟨fF,h,hi,ha,fh⟩:=(read _ _).mp fa
    obtain ⟨gF,t,ti,tb,gt⟩:=(read _ _).mp gb
    obtain ⟨h0,h0I,rfl⟩:=(e.full I h).mp hi
    obtain ⟨t0,t0I,rfl⟩:=(e.full I t).mp ti
    have ek:=image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full kf
    obtain ⟨a0,a0d,rfl⟩:=(e.full δ a).mp (ek.output_mem_of_pairMember ha)
    obtain ⟨b0,b0d,rfl⟩:=(e.full δ b).mp (ek.output_mem_of_pairMember tb)
    have fh':= (eqRead f h0).mpr fh
    have gt':= (eqRead g t0).mpr gt
    have eq:= (comp h0 t0 a0 b0 ((ent h0 a0 k).mpr ha) ((ent t0 b0 k).mpr tb))
    have ff: M.IsSetFunction J f:=(space f (e.mem.mp fF)).1
    have gg: M.IsSetFunction J g:=(space g (e.mem.mp gF)).1
    have hf: M.IsSetFunction J h0:=(space h0 (fi h0 h0I)).1
    have tf: M.IsSetFunction J t0:=(space t0 (fi t0 t0I)).1
    have eqA:ZhuGenericEq e H h0 t0↔ZhuGenericEq e H f g:=by
      exact ⟨fun h=>zhu_generic_eq_trans Z B tf (zhu_generic_eq_trans Z B hf fh' h) (zhu_generic_eq_symm gt'),
        fun h=>zhu_generic_eq_trans Z B gg (zhu_generic_eq_trans Z B ff (zhu_generic_eq_symm fh') h) gt'⟩
    have ltA:ZhuGenericLt e H h0 t0↔ZhuGenericLt e H f g:=
      ⟨zhu_generic_lt_change Z B hf tf (zhu_generic_eq_symm fh') (zhu_generic_eq_symm gt'),
        zhu_generic_lt_change Z B ff gg fh' gt'⟩
    exact ⟨(show e.map a0=e.map b0↔a0=b0 from ⟨fun h=>e.inj h,congrArg e.map⟩).trans (eq.1.trans eqA),
      e.mem.trans (eq.2.trans ltA)⟩

#print axioms zhu_generic_ordinal_rank
end UltimateL.RouteCol
