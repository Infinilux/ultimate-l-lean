import UltimateL_PrelimInternalAtom
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Extension.GenericSet

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Stationary
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.Model.Forcing.Internal
universe u w
variable {M : Structure.{u}} {W : Structure.{w}}
    (Z : M.Models ZF) (Y : W.Models ZF)
    {P R z b p s t S T : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M P R z) (gen : Generic_d M P R z G)
    (i : M.Domain → W.Domain) (inj : Function.Injective i)
    (full : ∀ a y, W.mem y (i a) ↔ ∃ x, M.mem x a ∧ i x = y)
    {H : W.Domain} (hH : ∀ y, W.mem y H ↔ ∃ p, G p ∧ i p = y)
local notation "E" => extension_l M Z P R z G
local notation "K" => ZF.modelsKP Z
local notation "L" => ZF.modelsKP Y

include Z in
/-- On two arbitrary supports a single ground model table suffices to
compare the values of all the names in both supports. -/
theorem joint_support (hs : Supp_d M P S) (ht : Supp_d M P T) :
    ∃ X, M.MemberSubset S X ∧ M.MemberSubset T X ∧ Supp_d M P X := by
  obtain ⟨A,read⟩ := KP.exists_pair K S T
  obtain ⟨U,mem⟩ := KP.exists_union K A
  have su : M.MemberSubset S U := fun u h => (mem u).mpr ⟨S,(read S).mpr (.inl rfl),h⟩
  have tu : M.MemberSubset T U := fun u h => (mem u).mpr ⟨T,(read T).mpr (.inr rfl),h⟩
  refine ⟨U,su,tu,?_⟩
  intro u hu p hp
  obtain ⟨B,hB,ub⟩ := (mem u).mp hu
  rcases (read B).mp hB with rfl|rfl
  · obtain ⟨x,b,pair,xs,bp⟩ := hs u ub p hp
    exact ⟨x,b,pair,su x xs,bp⟩
  · obtain ⟨x,b,pair,xt,bp⟩ := ht u ub p hp
    exact ⟨x,b,pair,tu x xt,bp⟩

include Z Y O gen inj full hH

theorem quotient_table (hs : Supp_d M P S) (ht : Supp_d M P T) :
    ∃ F : W.Domain, ∀ s t, M.mem s S → M.mem t T →
      ∀ x y : (E).Domain, Qval_d M P R z G s x → Qval_d M P R z G t y →
        ((∃ p, W.mem p H ∧ Rel_d W F p (i s) (i t)) ↔ x = y) := by
  obtain ⟨U,su,tu,hu⟩ := joint_support Z hs ht
  obtain ⟨X,hx⟩ := triple_carrier_l M K P U
  obtain ⟨F,hf⟩ := bisim_max_support_l M K (ZF.separates_l Z) (R:=R) (z:=z) hu hx
  refine ⟨i F,fun s t ss tt x y sx ty => ?_⟩
  have eq p (gp : G p) := eq_force_local_l M K hu hx hf (gen.proper p gp).1 (su s ss) (tu t tt)
  apply Iff.trans _ (qval_eq_l O Z gen sx ty)
  constructor
  · rintro ⟨p,ph,hit⟩
    obtain ⟨q,gq,rfl⟩ := (hH p).mp ph
    exact ⟨q,gq,(eq q gq).mpr (lower_rel Z Y i inj full hit)⟩
  · rintro ⟨p,gp,hp⟩
    exact ⟨i p,(hH _).mpr ⟨p,gp,rfl⟩,raise_rel i full ((eq p gp).mp hp)⟩

omit Z Y O gen inj full hH
/-- Two external relations witnessing both directions of membership
transport. Agreement on predecessors gives agreement at the roots. -/
def Predecessors (M : Structure) (W : Structure) (C : M.Domain → W.Domain → Prop)
    (x : M.Domain) (y : W.Domain) : Prop :=
  (∀ u, M.mem u x → ∃ v, W.mem v y ∧ C u v) ∧
  (∀ v, W.mem v y → ∃ u, M.mem u x ∧ C u v)

theorem compare_roots {C D : M.Domain → W.Domain → Prop}
    (xm : Extensional M) (xw : Extensional W)
    {x x' : M.Domain} {y y' : W.Domain} (l : Predecessors M W C x y)
    (r : Predecessors M W D x' y')
    (step : ∀ u v u' v', W.mem v y → C u v → D u' v' → (u = u' ↔ v = v')) :
    x = x' ↔ y = y' := by
  constructor
  · rintro rfl
    apply xw.eq_of_same_members
    intro v
    constructor
    · intro vy
      obtain ⟨u,ux,uv⟩ := l.2 v vy
      obtain ⟨w,wy,uw⟩ := r.1 u ux
      exact ((step u v u w vy uv uw).mp rfl).symm ▸ wy
    · intro vy
      obtain ⟨u,ux,uv⟩ := r.2 v vy
      obtain ⟨w,wy,uw⟩ := l.1 u ux
      exact (step u w u v wy uw uv).mp rfl ▸ wy
  · rintro rfl
    apply xm.eq_of_same_members
    intro u
    constructor
    · intro ux
      obtain ⟨v,vy,uv⟩ := l.1 u ux
      obtain ⟨w,wx,wv⟩ := r.2 v vy
      exact ((step u v w v vy uv wv).mpr rfl).symm ▸ wx
    · intro ux
      obtain ⟨v,vy,uv⟩ := r.1 u ux
      obtain ⟨w,wx,wv⟩ := l.2 v vy
      exact (step w v u v vy wv uv).mpr rfl ▸ wx

def PairedValue (M W : Structure) (P R z S : M.Domain) (G : M.Domain → Prop)
    (i : M.Domain → W.Domain) (F : W.Domain) (x : Name_quot_l M P R z G) (y : W.Domain) : Prop :=
  ∃ t, M.mem t S ∧ Qval_d M P R z G t x ∧ Rd_entry_d (i t) y F

variable {A B F D V K' : W.Domain}
include Z Y O gen inj full hH

theorem paired_predecessors (hs : Supp_d M P S)
    (edges : Nv_edges_d H (i S) A) (ev : Wc_map_d (i S) A B F)
    {x : (E).Domain} {y : W.Domain} (xy : PairedValue M W P R z S G i F x y) :
    Predecessors E W (PairedValue M W P R z S G i F) x y := by
  obtain ⟨t,ts,tx,ty⟩ := xy
  have pair := image_entry_iff_l i inj full (KP.exists_pair K) Y.1
  have read := (ev.graph_l.2 _ _ ty).2.2
  constructor
  · intro u ux
    obtain ⟨s,p,sp,hp,su⟩ := (qval_mem_l O Z gen tx).mp ux
    have ss := (supp_entry_l M hs ts sp).1
    have iss := (full S _).mpr ⟨s,ss,rfl⟩
    obtain ⟨v,_,sv⟩ := ev.function.2.1 (i s) iss
    have st := (edges.read (i s) (i t)).mpr ⟨iss,(full S _).mpr ⟨t,ts,rfl⟩,i p,
      (hH _).mpr ⟨p,hp,rfl⟩,(pair s p t).mp sp⟩
    exact ⟨v,(read v).mpr ⟨i s,iss,st,sv⟩,s,ss,su,sv⟩
  · intro v vy
    obtain ⟨w,ws,wt,wv⟩ := (read v).mp vy
    obtain ⟨s,ss,rfl⟩ := (full S w).mp ws
    obtain ⟨_,_,q,hq,sq⟩ := (edges.read _ _).mp wt
    obtain ⟨p,hp,rfl⟩ := (hH q).mp hq
    obtain ⟨u,su⟩ := name_value_l (R:=R) (z:=z) (U:=G) ⟨S,ss,hs⟩
    exact ⟨u,(qval_mem_l O Z gen tx).mpr ⟨s,p,(pair s p t).mpr sq,hp,su⟩,s,ss,su,wv⟩

set_predicate Clash_d / clash_m (S T F K₂ H L' y) in W using (Extensional W) :=
  ⟪∃ s ∈ S, ∃ t ∈ T, ∃ v, rd_entry0_sat_l(s,y,F) ∧ rd_entry0_sat_l(t,v,K₂) ∧
    ¬ ((∃ p ∈ H, rel_sat_l(L',p,s,t)) ↔ Formula.satisfies_extensionalEq_iff_eq(y,v))⟫

omit Z O gen inj full hH in
theorem comparison_test (S T F K₂ V H L' : W.Domain) :
    ∃ Bad, ∀ y, W.mem y Bad ↔ W.mem y V ∧
      ∃ s, W.mem s S ∧ ∃ t, W.mem t T ∧ ∃ v,
        Rd_entry_d s y F ∧ Rd_entry_d t v K₂ ∧
        ¬ ((∃ p, W.mem p H ∧ Rel_d W L' p s t) ↔ y = v) := by
  obtainₛ Bad, test := ⟪y ∈ V | clash_sat_l(S,T,F,K₂,H,L',y)⟫
  exact ⟨Bad,test⟩

/-- The comparison test is an actual set in W. Descend on a *minimal
offending value in W*, rather than externally descending through M. -/
theorem paired_compare (hs : Supp_d M P S) (ht : Supp_d M P T)
    (edges : Nv_edges_d H (i S) A) (ev : Wc_map_d (i S) A B F)
    (edges' : Nv_edges_d H (i T) D) (ev' : Wc_map_d (i T) D V K')
    {x x' : (E).Domain} {y y' : W.Domain} (xy : PairedValue M W P R z S G i F x y)
    (xy' : PairedValue M W P R z T G i K' x' y') : x = x' ↔ y = y' := by
  obtain ⟨L',table⟩ := quotient_table Z Y O gen i inj full hH hs ht
  obtain ⟨Bad,test⟩ := comparison_test Y (i S) (i T) F K' B H L'
  have good {u v : (E).Domain} {a c : W.Domain} (ua : PairedValue M W P R z S G i F u a)
      (vc : PairedValue M W P R z T G i K' v c) (notbad : ¬ W.mem a Bad) :
      u = v ↔ a = c := by
    obtain ⟨r,rs,ru,ra⟩ := ua
    obtain ⟨q,qt,qv,qc⟩ := vc
    refine (table r q rs qt u v ru qv).symm.trans (Classical.byContradiction ?_)
    intro no
    exact notbad ((test a).mpr ⟨(ev.function.bound_l ra).2,i r,(full S _).mpr ⟨r,rs,rfl⟩,
      i q,(full T _).mpr ⟨q,qt,rfl⟩,c,ra,qc,no⟩)
  refine good xy xy' (fun bad => ?_)
  obtain ⟨a,ab,min⟩ := KP.mem_minimal_exists_d L ⟨y,bad⟩
  obtain ⟨_,r,rs,q,qt,c,ra,qc,no⟩ := (test a).mp ab
  obtain ⟨s,ss,rfl⟩ := (full S r).mp rs
  obtain ⟨t,tt,rfl⟩ := (full T q).mp qt
  obtain ⟨u,su⟩ := name_value_l (R:=R) (z:=z) (U:=G) ⟨S,ss,hs⟩
  obtain ⟨v,tv⟩ := name_value_l (R:=R) (z:=z) (U:=G) ⟨T,tt,ht⟩
  have l := paired_predecessors Z Y O gen i inj full hH hs edges ev ⟨s,ss,su,ra⟩
  have r' := paired_predecessors Z Y O gen i inj full hH ht edges' ev' ⟨t,tt,tv,qc⟩
  exact no ((table s t ss tt u v su tv).trans (compare_roots (extension_ext_l O Z gen)
    Y.1 l r' (fun _ b _ _ ba ub vd => good ub vd (fun h => min b h ba))))

set_predicate CheckClash_d / checkClash_m (b F v) in W using (Extensional W) :=
  ⟪∃ t w, rd_entry0_sat_l(t,v,F) ∧ check_sat_l(b,w,t) ∧
    ¬ Formula.satisfies_extensionalEq_iff_eq(v,w)⟫

omit Z O gen inj full hH in
/-- Checked names evaluate to their actual argument by internal
foundation on the target of the evaluation map. -/
theorem checked_evaluation {P H b S A B F : W.Domain}
    (hb : W.mem b H) (hs : Supp_d W P S)
    (edges : Nv_edges_d H S A) (ev : Wc_map_d S A B F)
    {s x y} (sy : Rd_entry_d s y F) (check : Check_d W b x s) : y = x := by
  obtainₛ Bad,test := ⟪v ∈ B | checkClash_sat_l(b,F,v)⟫
  apply Classical.byContradiction
  intro ne
  obtain ⟨v,vbad,min⟩ := KP.mem_minimal_exists_d L
    ⟨y,(test y).mpr ⟨(ev.function.bound_l sy).2,s,x,sy,check,ne⟩⟩
  obtain ⟨_,t,w,tv,c,bad⟩ := (test v).mp vbad
  have ih {r u m} (rv : W.mem u v) (ru : Rd_entry_d r u F) (rc : Check_d W b m r) : u = m :=
    Classical.byContradiction fun no =>
      min u ((test u).mpr ⟨(ev.function.bound_l ru).2,r,m,ru,rc,no⟩) rv
  have eq := check_entry_l W Y.1 (check_ind_l W Y) (KP.exists_pair L) c
  have pred := (ev.graph_l.2 _ _ tv).2.2
  apply bad
  apply Y.1.eq_of_same_members
  intro u
  constructor
  · intro uv
    obtain ⟨r,_,rt,ru⟩ := (pred u).mp uv
    obtain ⟨_,_,p,_,rp⟩ := (edges.read r t).mp rt
    obtain ⟨_,m,mw,rc⟩ := (eq r p).mp rp
    exact (ih uv ru rc).symm ▸ mw
  · intro uw
    obtain ⟨r,rc⟩ := check_exists_l W Y.1 (check_ind_l W Y) (check_ops_l W Y) b u
    have rb := (eq r b).mpr ⟨rfl,u,uw,rc⟩
    have ts := (ev.function.bound_l tv).1
    have rs := (supp_entry_l W hs ts rb).1
    obtain ⟨m,_,rm⟩ := ev.function.2.1 r rs
    have mv := (pred m).mpr ⟨r,rs,(edges.read r t).mpr ⟨rs,ts,b,hb,rb⟩,rm⟩
    exact ih mv rm rc ▸ mv

/-- A value in the common universe, with the name support and evaluation
graph witnessing that value. -/
def NameImage (M W : Structure) (P R z : M.Domain) (G : M.Domain → Prop)
    (i : M.Domain → W.Domain) (H : W.Domain) (x : Name_quot_l M P R z G) (y : W.Domain) : Prop :=
  ∃ S A B F, Supp_d M P S ∧ Nv_edges_d H (i S) A ∧ Wc_map_d (i S) A B F ∧
    PairedValue M W P R z S G i F x y

omit O gen inj hH in
theorem nameImage_exists (H : W.Domain) (x : (E).Domain) :
    ∃ y, NameImage M W P R z G i H x y := by
  obtain ⟨t,⟨S,ts,supp⟩,tx⟩ := value_name_l x
  obtain ⟨A,B,F,edges,ev⟩ := nv_eval_exists_l Y H (i S)
  obtain ⟨y,_,ty⟩ := ev.function.2.1 (i t) ((full S _).mpr ⟨t,ts,rfl⟩)
  exact ⟨y,S,A,B,F,supp,edges,ev,t,ts,tx,ty⟩

theorem nameImage_compare {x x' : (E).Domain} {y y' : W.Domain}
    (xy : NameImage M W P R z G i H x y)
    (xy' : NameImage M W P R z G i H x' y') : x = x' ↔ y = y' := by
  obtain ⟨_,_,_,_,supp,edges,ev,h⟩ := xy
  obtain ⟨_,_,_,_,supp',edges',ev',h'⟩ := xy'
  exact paired_compare Z Y O gen i inj full hH supp supp' edges ev edges' ev' h h'

theorem nameImage_predecessors {x : (E).Domain} {y : W.Domain}
    (xy : NameImage M W P R z G i H x y) :
    Predecessors E W (NameImage M W P R z G i H) x y := by
  obtain ⟨S,A,B,F,supp,edges,ev,h⟩ := xy
  have p := paired_predecessors Z Y O gen i inj full hH supp edges ev h
  exact ⟨fun u ux => (p.1 u ux).imp fun v h => ⟨h.1,S,A,B,F,supp,edges,ev,h.2⟩,
    fun v vy => (p.2 v vy).imp fun u h => ⟨h.1,S,A,B,F,supp,edges,ev,h.2⟩⟩

def Evaluates (M W : Structure) (P R z : M.Domain) (G : M.Domain → Prop)
    (i : M.Domain → W.Domain) (H : W.Domain) (j : Name_quot_l M P R z G → W.Domain) : Prop :=
  ∀ S τ, Supp_d M P S → M.mem τ S → ∀ x, Qval_d M P R z G τ x →
    ∀ y, Nv_value_d H (i S) (i τ) y ↔ y = j x

/-- A genuine realization of the forcing extension inside any larger
ZF model containing the generic set. All well-foundedness arguments
are internal to that model; neither ground membership nor quotient
membership is assumed externally well-founded. -/
theorem internal_realize :
    ∃ j : (E).Domain → W.Domain, Function.Injective j ∧
      (∀ a y, W.mem y (j a) ↔ ∃ t, (E).mem t a ∧ j t = y) ∧
      (∀ x y, Gval_d M P R z G x y → j y = i x) ∧ Evaluates M W P R z G i H j := by
  let j (x : (E).Domain) := Classical.choose (nameImage_exists Z Y i full H x)
  have hj (x) : NameImage M W P R z G i H x (j x) :=
    Classical.choose_spec (nameImage_exists Z Y i full H x)
  have unique {x y} (v : NameImage M W P R z G i H x y) : y = j x :=
    (nameImage_compare Z Y O gen i inj full hH v (hj x)).mp rfl
  refine ⟨j,fun {a b} h => (nameImage_compare Z Y O gen i inj full hH (hj a) (hj b)).mpr h,
    fun a y => ?_,?_,?_⟩
  · have mem := nameImage_predecessors Z Y O gen i inj full hH (hj a)
    constructor
    · intro ya
      obtain ⟨x,xa,xy⟩ := mem.2 y ya
      exact ⟨x,xa,(unique xy).symm⟩
    · rintro ⟨x,xa,rfl⟩
      obtain ⟨v,va,xv⟩ := mem.1 x xa
      exact unique xv ▸ va
  · rintro x y ⟨b,t,gb,ct,ty⟩
    obtain ⟨S,ts,supp⟩ := qval_name_l ty
    obtain ⟨A,B,F,edges,ev⟩ := nv_eval_exists_l Y H (i S)
    obtain ⟨v,_,tv⟩ := ev.function.2.1 (i t) ((full S _).mpr ⟨t,ts,rfl⟩)
    have same := checked_evaluation Y ((hH _).mpr ⟨b,gb,rfl⟩)
      ((image_supp_l K Y.1 i inj full).mp supp) edges ev tv
      (image_check_l i inj full K Y.1 ct)
    exact (unique ⟨S,A,B,F,supp,edges,ev,t,ts,ty,tv⟩).symm.trans same
  · intro S t supp ts x tx y
    constructor
    · rintro ⟨_,A,B,F,edges,ev,ty⟩
      exact unique ⟨S,A,B,F,supp,edges,ev,t,ts,tx,ty⟩
    · rintro rfl
      obtain ⟨A,B,F,edges,ev⟩ := nv_eval_exists_l Y H (i S)
      have hit := (full S _).mpr ⟨t,ts,rfl⟩
      obtain ⟨v,_,tv⟩ := ev.function.2.1 (i t) hit
      have eq : v = j x := unique ⟨S,A,B,F,supp,edges,ev,t,ts,tx,tv⟩
      exact ⟨hit,A,B,F,edges,ev,eq ▸ tv⟩

end UltimateL.Prelim
