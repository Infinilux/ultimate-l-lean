import YesMetaZFC.Model.Forcing.Names.ActualValuation
import YesMetaZFC.Model.Forcing.Ground.NameComparison
import UltimateL_RelativeTrace

/-! Internal agreement of accepted-name valuations on closed supports. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

theorem gh_larson_native_values_agree_on_closed_support (Z : M.Models ZF)
    {H S T R R' X X' F F' : M.Domain}
    (incl : M.MemberSubset S T)
    (closed : ∀ a b p, M.mem a S → M.mem p H → Entry_d M b p a → M.mem b S)
    (er : Nv_edges_d H S R) (er' : Nv_edges_d H T R')
    (v : Wc_map_d S R X F) (v' : Wc_map_d T R' X' F') :
    ∀ a x y, Rd_entry_d a x F → Rd_entry_d a y F' → x = y := by
  let K := ZF.modelsKP Z
  obtainₛ Y, bad := ⟪a ∈ S | ∃ x ∈ X, ∃ y ∈ X',
    rd_entry0_sat_l(a, x, F) ∧ rd_entry0_sat_l(a, y, F') ∧ ¬ x = y⟫ via₀ K
  have sub : M.MemberSubset Y S := fun a ha => ((bad a).mp ha).1
  have sameEdges {a b} (ha : M.mem a S) :
      Rd_entry_d b a R ↔ Rd_entry_d b a R' := by
    constructor
    · intro h
      obtain ⟨hb, _, p, hp, hh⟩ := (er.read b a).mp h
      exact (er'.read b a).mpr ⟨incl b hb, incl a ha, p, hp, hh⟩
    · intro h
      obtain ⟨_, _, p, hp, hh⟩ := (er'.read b a).mp h
      exact (er.read b a).mpr ⟨closed a b p ha hp hh, ha, p, hp, hh⟩
  intro a x y ax ay
  apply Classical.byContradiction
  intro neq
  have ma := v.function.bound_l ax
  have my := v'.function.bound_l ay
  have aY : M.mem a Y := (bad a).mpr ⟨ma.1,x,ma.2,y,my.2,ax,ay,neq⟩
  obtain ⟨b,hb,least⟩ := v.well_founded_l K Y sub ⟨a,aY⟩
  obtain ⟨bS,l,hl,r,hr,bl,br,diff⟩ := (bad b).mp hb
  apply diff (Z.1.eq_of_same_members l r fun t => ?_)
  constructor
  · intro tl
    obtain ⟨c,cS,cbr,ct⟩ := (v.graph_l.2 b l bl).2.2 t |>.mp tl
    obtain ⟨t', ht', ct'⟩ := v'.function.2.1 c (incl c cS)
    have ht := (v.function.bound_l ct).2
    have eq : t = t' := by
      apply Classical.byContradiction
      intro nt
      exact least c ((bad c).mpr ⟨cS,t,ht,t',ht',ct,ct',nt⟩) cbr
    exact ((v'.graph_l.2 b r br).2.2 t).mpr ⟨c,incl c cS,(sameEdges bS).mp cbr,eq.symm ▸ ct'⟩
  · intro tr
    obtain ⟨c,_,cbr,ct⟩ := (v'.graph_l.2 b r br).2.2 t |>.mp tr
    have edge := (sameEdges bS).mpr cbr
    have cS := ((er.read c b).mp edge).1
    obtain ⟨t', ht', ct'⟩ := v.function.2.1 c cS
    have ht := (v'.function.bound_l ct).2
    have eq : t' = t := by
      apply Classical.byContradiction
      intro nt
      exact least c ((bad c).mpr ⟨cS,t',ht',t,ht,ct',ct,nt⟩) edge
    exact ((v.graph_l.2 b l bl).2.2 t).mpr ⟨c,cS,edge,eq ▸ ct'⟩
/-- Each name has one ambient value, independent of the chosen actual
name support. Both supports may come from different inner fragments. -/
theorem gh_larson_native_value_functional (Z : M.Models ZF)
    {B H τ : M.Domain} (named : Name_d M B τ) :
    ∃ x, (∃ S, Supp_d M B S ∧ Nv_value_d H S τ x) ∧
      ∀ y, (∃ S, Supp_d M B S ∧ Nv_value_d H S τ y) → y = x := by
  let K := ZF.modelsKP Z
  have unique {S T x y : M.Domain} (s : Supp_d M B S) (t : Supp_d M B T)
      (xv : Nv_value_d H S τ x) (yv : Nv_value_d H T τ y) : x = y := by
    obtain ⟨τS,R,X,F,er,v,edge⟩ := xv
    obtain ⟨τT,R',X',F',er',v',edge'⟩ := yv
    obtain ⟨L,pair⟩ := KP.exists_pair K S T
    obtain ⟨U,un⟩ := KP.exists_union K L
    have su : M.MemberSubset S U := fun a ha => (un a).mpr ⟨S,(pair S).mpr (Or.inl rfl),ha⟩
    have tu : M.MemberSubset T U := fun a ha => (un a).mpr ⟨T,(pair T).mpr (Or.inr rfl),ha⟩
    obtain ⟨D,A,G,e,g⟩ := nv_eval_exists_l Z H U
    obtain ⟨u,_,vedge⟩ := g.function.2.1 τ (su τ τS)
    have eqS := gh_larson_native_values_agree_on_closed_support Z su
      (fun _ _ _ hs _ eb => (supp_entry_l M s hs eb).1) er e v g τ x u edge vedge
    have eqT := gh_larson_native_values_agree_on_closed_support Z tu
      (fun _ _ _ hs _ eb => (supp_entry_l M t hs eb).1) er' e v' g τ y u edge' vedge
    exact eqS.trans eqT.symm
  obtain ⟨S,τS,s⟩ := named
  obtain ⟨R,X,F,er,v⟩ := nv_eval_exists_l Z H S
  obtain ⟨x,_,edge⟩ := v.function.2.1 τ τS
  exact ⟨x, ⟨S,s,τS,R,X,F,er,v,edge⟩,fun y ⟨T,t,yv⟩ =>
    unique t s yv ⟨τS,R,X,F,er,v,edge⟩⟩

open UltimateL.Sealing

/-- The value of a ground name, computed on the image of a ground support. -/
def GhLarsonFibreValue {N : Structure.{u}} (e : FullMap N M)
    (B τ : N.Domain) (H x : M.Domain) : Prop :=
  ∃ S, N.mem τ S ∧ Supp_d N B S ∧ Nv_value_d H (e.map S) (e.map τ) x

theorem gh_larson_fibre_values_exist {N : Structure.{u}} (Z : M.Models ZF)
    (W : N.Models ZF) (e : FullMap N M)
    {B τ : N.Domain} (H : M.Domain) (name : Name_d N B τ) :
    ∃ x, GhLarsonFibreValue e B τ H x ∧ ∀ y, GhLarsonFibreValue e B τ H y → y = x := by
  obtain ⟨S,τS,s⟩ := name
  have mt := (image_member_l e.map e.inj e.full).mpr τS
  obtain ⟨R,X,F,er,v⟩ := nv_eval_exists_l Z H (e.map S)
  obtain ⟨x,_,edge⟩ := v.function.2.1 (e.map τ) mt
  have vx : Nv_value_d H (e.map S) (e.map τ) x := ⟨mt,R,X,F,er,v,edge⟩
  have fs {U : N.Domain} (u : Supp_d N B U) : Supp_d M (e.map B) (e.map U) :=
    (image_supp_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mp u
  obtain ⟨z,_,one⟩ := gh_larson_native_value_functional Z
    (show Name_d M (e.map B) (e.map τ) from ⟨e.map S,mt,fs s⟩) (H := H)
  refine ⟨x, ⟨S,τS,s,vx⟩, fun y ⟨U,_,u,vy⟩ => ?_⟩
  exact (one y ⟨e.map U,fs u,vy⟩).trans (one x ⟨e.map S,fs s,vx⟩).symm

theorem gh_larson_fibre_value_member {N : Structure.{u}} (Z : M.Models ZF)
    (W : N.Models ZF) (e : FullMap N M)
    {B τ : N.Domain} {H x : M.Domain}
    (small : M.MemberSubset H (e.map B)) (value : GhLarsonFibreValue e B τ H x) (y : M.Domain) :
    M.mem y x ↔ ∃ σ p, Entry_d N σ p τ ∧ M.mem (e.map p) H ∧ GhLarsonFibreValue e B σ H y := by
  obtain ⟨S,τS,s,τm,R,X,F,er,v,edge⟩ := value
  have em {a b} : M.mem (e.map a) (e.map b) ↔ N.mem a b :=
    image_member_l e.map e.inj e.full
  have pair := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  constructor
  · intro hy
    obtain ⟨u,us,ur,ue⟩ := ((v.graph_l.2 _ _ edge).2.2 y).mp hy
    obtain ⟨a,as,ea⟩ := (e.full S u).mp us
    obtain ⟨_,_,p,ph,pt⟩ := (er.read u (e.map τ)).mp ur
    obtain ⟨b,_,eb⟩ := (e.full B p).mp (small p ph)
    subst u
    subst p
    exact ⟨a,b,(pair a b τ).mpr pt,ph,S,as,s,us,R,X,F,er,v,ue⟩
  · rintro ⟨a,p,ap,ph,ay⟩
    have as := (supp_entry_l N s τS ap).1
    obtain ⟨u,_,ue⟩ := v.function.2.1 (e.map a) (em.mpr as)
    obtain ⟨z,_,one⟩ := gh_larson_fibre_values_exist Z W e H (show Name_d N B a from ⟨S,as,s⟩)
    have au : GhLarsonFibreValue e B a H u := ⟨S,as,s,em.mpr as,R,X,F,er,v,ue⟩
    have eq : y = u := (one y ay).trans (one u au).symm
    subst y
    exact ((v.graph_l.2 _ _ edge).2.2 u).mpr
      ⟨e.map a,em.mpr as,(er.read _ _).mpr ⟨em.mpr as,τm,e.map p,ph,(pair a p τ).mp ap⟩,ue⟩

/-- Any full class containing the ground and the actual filter contains
every resulting name value. -/
theorem gh_larson_fibre_value_in_intermediate {N K : Structure.{u}} (Z : M.Models ZF)
    (W : N.Models ZF) (J : K.Models ZF)
    (e : FullMap N M) (k : FullMap K M) (f : FullMap N K)
    (agree : ∀ a, k.map (f.map a) = e.map a)
    {B τ : N.Domain} {H : K.Domain} {x : M.Domain}
    (v : GhLarsonFibreValue e B τ (k.map H) x) : ∃ y, k.map y = x := by
  obtain ⟨S,τS,s,v⟩ := v
  have fs := (image_supp_l (ZF.modelsKP W) J.1 f.map f.inj f.full).mp s
  have mt := (image_member_l f.map f.inj f.full).mpr τS
  obtain ⟨R,X,F,er,ev⟩ := nv_eval_exists_l J H (f.map S)
  obtain ⟨w,_,tw⟩ := ev.function.2.1 (f.map τ) mt
  obtain ⟨er',ev'⟩ := nv_eval_image_l J Z k.map k.inj k.full er ev
  have p : Entry_d K (f.map τ) w F := tw
  have q := (image_entry_iff_l k.map k.inj k.full (KP.exists_pair (ZF.modelsKP J)) Z.1
    (f.map τ) w F).mp p
  have named : GhLarsonFibreValue e B τ (k.map H) (k.map w) := by
    refine ⟨S,τS,s,(image_member_l e.map e.inj e.full).mpr τS,k.map R,k.map X,k.map F,?_,?_,?_⟩
    · simpa only [agree] using er'
    · simpa only [agree] using ev'
    · obtain ⟨r,rp,rf⟩ := q
      rw [← agree τ]
      exact ⟨r,rp,rf⟩
  obtain ⟨a,_,one⟩ := gh_larson_fibre_values_exist Z W e (k.map H)
    (show Name_d N B τ from ⟨S,τS,s⟩)
  exact ⟨w,(one (k.map w) named).trans (one x ⟨S,τS,s,v⟩).symm⟩

set_predicate gh_check_read_d / gh_check_read_m (a b S H) in M :=
  ⟪∀ t y, check_sat_l(b,a,t) ∧ nv_value_sat_l(H,S,t,y) → y = a⟫

/-- A checked name whose coefficient belongs to H has exactly its
original value in the ambient valuation, by native member induction. -/
theorem gh_larson_check_native_value (Z : M.Models ZF)
    {B a b τ H S x : M.Domain} (bh : M.mem b H)
    (sup : Supp_d M B S) (check : Check_d M b a τ) (v : Nv_value_d H S τ x) : x = a := by
  let K := ZF.modelsKP Z
  let ρ : Env M 3 := ⟨fun i => [b,S,H].get i,fun _ => b⟩
  let φ : UnarySchema 3 := {code := closedₛ gh_check_read_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)}
  have read a : φ.denote ρ a ↔
      ∀ t y, Check_d M b a t → Nv_value_d H S t y → y = a := by
    have h := gh_check_read_sat_l (M:=M) Z.1 (ρ.push a) (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    exact (show φ.denote ρ a ↔ gh_check_read_d a b S H from h).trans
      ⟨fun p t y h v => Z.1.eq_of_same_members y a (p t y ⟨h,v⟩),
       fun p t y ⟨h,v⟩ w => (p t y h v) ▸ Iff.rfl⟩
  have ind := check_ind_l M Z φ ρ (fun a ih => (read a).mpr (by
    intro t y ca tv
    obtain ⟨ts,R,X,F,edges,ev,edge⟩ := tv
    have readCh τ b' := check_entry_l M Z.1 (check_ind_l M Z) (KP.exists_pair K) ca τ b'
    apply Z.1.eq_of_same_members
    intro u
    refine ((ev.graph_l.2 t y edge).2.2 u).trans ⟨?_,?_⟩
    · rintro ⟨d,ds,de,du⟩
      obtain ⟨_,_,p,_,dp⟩ := (edges.read d t).mp de
      obtain ⟨_,c,ac,cd⟩ := (readCh d p).mp dp
      exact ((read c).mp (ih c ac) d u cd ⟨ds,R,X,F,edges,ev,du⟩).symm ▸ ac
    · intro hu
      obtain ⟨d,cd⟩ := check_child_l M ca hu
      have dt := (readCh d b).mpr ⟨rfl,u,hu,cd⟩
      have ds := (supp_entry_l M sup ts dt).1
      obtain ⟨w,_,dw⟩ := ev.function.2.1 d ds
      have eq := (read u).mp (ih u hu) d w cd ⟨ds,R,X,F,edges,ev,dw⟩
      exact ⟨d,ds,(edges.read d t).mpr ⟨ds,ts,b,bh,dt⟩,eq ▸ dw⟩))
  exact (read a).mp (ind a) τ x check v

#print axioms gh_larson_native_values_agree_on_closed_support
#print axioms gh_larson_native_value_functional
#print axioms gh_larson_fibre_values_exist
#print axioms gh_larson_fibre_value_member
#print axioms gh_larson_fibre_value_in_intermediate
#print axioms gh_larson_check_native_value
end UltimateL.Intro.RankMarker
