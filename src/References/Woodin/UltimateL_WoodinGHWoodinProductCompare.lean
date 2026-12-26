import UltimateL_WoodinGHWoodinProductGlobal

/-! # Comparing native values across two different HOD families

A common representative has the same value in both products. A
predecessor function that is only known to belong to one family is
trimmed on a measure-one set where it belongs to the shared object.
Transitivity of the other HOD then supplies the other ground membership.
The comparison uses internal induction on a set relation; neither
model inclusion nor external well-foundedness is assumed. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F Q X Y A R B S : M.Domain}

include Z in
theorem cross_eq (u : IsFilter_d (ℳ:=M) I U) (f : Section I F) (g : Section I Q) :
    RawEq U f.graph g.graph ↔ Large I U (fun i => val f i = val g i) := by
  constructor
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    obtain ⟨t,it,jt⟩ := a i.val hi
    exact (value_eq Z f it).trans (value_eq Z g jt).symm
  · rintro ⟨A,au,a⟩
    refine ⟨A,au,fun i hi => ?_⟩
    let j : Index I := ⟨i,u.1 A au i hi⟩
    exact ⟨_,val_entry f j,(a j hi).symm ▸ val_entry g j⟩

theorem raw_symm {f g : M.Domain} : RawEq U f g → RawEq U g f := by
  rintro ⟨A,au,h⟩
  exact ⟨A,au,fun i hi => (h i hi).imp fun _ q => q.symm⟩

include Z in
private theorem cross_predecessor (u : IsFilter_d (ℳ:=M) I U)
    (s : Stage I U F X A R) (t : Stage I U Q Y B S) (yt : M.TransitiveSet Y)
    {z : M.Domain} (empty : ∀ v, ¬M.mem v z) (zy : M.mem z Y)
    {f g c : M.Domain} (fa : M.mem f A) (gb : M.mem g B) (ca : M.mem c A)
    (eq : RawEq U f g) (edge : Rd_entry_d c f R) :
    ∃ d, M.mem d B ∧ RawEq U c d ∧ Rd_entry_d d g S := by
  let v := repSection s ca
  let a := repSection s fa
  let b := repSection t gb
  have inrow := (raw_mem Z u v a).mp ((s.edges c f).mp edge).2.2
  have same := (cross_eq Z u a b).mp eq
  obtain ⟨D,du,good⟩ := large_mono (large_and u inrow same) (q:=fun i => M.mem (val v i) (val b i))
    (fun _ h => h.2 ▸ h.1)
  obtainₛ (point) d,df,read := ⟪i ∈ I ↦ x ∈ Y | DefaultWitness(D,c,z,i,x)⟫ using J
  case value =>
    intro i ii
    by_cases h : M.mem i D
    · let j : Index I := ⟨i,ii⟩
      refine ⟨val v j,yt _ (b.fn.bound_l (val_entry b j)).2 _ (good j h),.inl ⟨h,val_entry v j⟩,fun x hx => ?_⟩
      exact value_eq Z v ((hx.resolve_right (fun q => q.1 h)).2)
    · exact ⟨z,zy,.inr ⟨h,rfl⟩,fun _ hx => (hx.resolve_left (fun q => h q.1)).2.symm⟩
  have hd : RowHod Q d := by
    intro i p x ip ix
    obtain ⟨ii,h⟩ := (read i x).mp ix
    rcases h with ⟨id,ic⟩|⟨_,rfl⟩
    · let j : Index I := ⟨i,ii⟩
      exact ha_trans_l (b.hod i p _ ip (val_entry b j)) ((value_eq Z v (i:=j) ic) ▸ good j id)
    · exact ha_ordinal_l Z false p (Structure.IsOrdinal.of_no_members empty)
  have db := (t.family d).mpr ⟨fn0_of_function_l K df,hd⟩
  have matchD (i) (id : M.mem i D) : Rd_entry_d i (val v ⟨i,u.1 D du i id⟩) d :=
    (read i _).mpr ⟨u.1 D du i id,.inl ⟨id,val_entry v ⟨i,u.1 D du i id⟩⟩⟩
  refine ⟨d,db,⟨D,du,fun i id => ⟨_,val_entry v ⟨i,u.1 D du i id⟩,matchD i id⟩⟩,(t.edges _ _).mpr ⟨db,gb,D,du,fun i id => ?_⟩⟩
  let j : Index I := ⟨i,u.1 D du i id⟩
  exact ⟨val v j,val b j,matchD i id,val_entry b j,good j id⟩

set_predicate EqualAcross / equalAcross_m (U A R B S f) in M :=
  ⟪∀ g ∈ B, RawEq(U,f,g) → ∀ x y, Wc_value_d(A,R,f,x) → Wc_value_d(B,S,g,y) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

include Z in
theorem native_compare (u : IsFilter_d (ℳ:=M) I U) {f g x y : M.Domain}
    (v : NativeValue I U F f x) (q : NativeValue I U Q g y) (eq : RawEq U f g) : x=y := by
  obtain ⟨X,A,R,z,xt,ex,zx,ss,fa,fx⟩ := v
  obtain ⟨Y,B,S,z',yt,ey,zy,tt,gb,gy⟩ := q
  let s := stage_formula.mp ss
  let t := stage_formula.mp tt
  let φ : UnarySchema 5 := ⟨closedₛ equalAcross_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest⟩
  let η : Env M 5 := ⟨fun i => [U,A,R,B,S].get i,fun _ => A⟩
  have law a : φ.denote η a ↔ EqualAcross U A R B S a := by
    simp only [φ,schema_eval,equalAcross_sat_l Z.1]; rfl
  apply (law f).mp (wf_rel_ind_sep_l (ZF.separates_l Z) s.wf φ η ?_ f fa) g gb eq x y fx gy
  intro a aa ih
  apply (law a).mpr
  intro b bb eq x y ax by₀
  apply Z.1.eq_of_same_members
  intro r
  rw [wc_value_equation_l Z.1 (ZF.separates_l Z) s.wf ax,wc_value_equation_l Z.1 (ZF.separates_l Z) t.wf by₀]
  constructor
  · rintro ⟨c,ca,ac,cr⟩
    obtain ⟨d,db,eqd,bd⟩ := cross_predecessor Z u s t yt ey zy aa bb ca eq ac
    obtain ⟨w,dw⟩ := wc_value_exists_l K (ZF.separates_l Z) t.wf db
    have rw₀ := (law c).mp (ih c ca ac) d db eqd r w cr dw
    exact ⟨d,db,bd,rw₀.symm ▸ dw⟩
  · rintro ⟨d,db,bd,dr⟩
    obtain ⟨c,ca,eqc,ac⟩ := cross_predecessor Z u t s xt ex zx bb aa db (raw_symm eq) bd
    obtain ⟨v,cv⟩ := wc_value_exists_l K (ZF.separates_l Z) s.wf ca
    have vr := (law c).mp (ih c ca ac) d db (raw_symm eqc) v r cv dr
    exact ⟨c,ca,ac,vr ▸ cv⟩

#print axioms native_compare
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
