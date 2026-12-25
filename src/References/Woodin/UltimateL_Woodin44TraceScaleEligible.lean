import UltimateL_Woodin44TraceJoinedEscape
/-! Source audit in the real UB trace. Any internal semiscale in the
actual trace AD model is an eligible ambient individually UB semiscale;
the ordinal-valued vectors are the *same vectors*, not merely some
new existence witness. This is not a native-code assertion in N. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private theorem split_move {w R z x y : N.Domain} (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R)) (zr : N.mem z R) (xr : N.mem x R) (yr : N.mem y R) :
    GhSplit W w z x y ↔ GhSplit Z (e.map w) (e.map z) (e.map x) (e.map y) := by
  obtain ⟨l,h,cl⟩ := gh_clock_exists W real.1
  have clock : GhDigits W w l h := ⟨cl.turns.left.1,cl.turns.right.1,cl.left_read,cl.right_read⟩
  have up : GhDigits Z (e.map w) (e.map l) (e.map h) := by
    refine ⟨image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.1,
      image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full clock.2.1,?_,?_⟩
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.1.1.1 i n).mp ent
      exact image_nat_add_l W Z e.map e.inj e.full real.1 (clock.1.input_mem_of_pairMember jv) (cl.left_read _ _ jv)
    · intro i n ent
      obtain ⟨j,v,jv,rfl,rfl⟩ := (image_entries_l e.map e.full clock.2.1.1.1 i n).mp ent
      obtain ⟨k,kw,add,succ⟩ := cl.right_read _ _ jv
      exact ⟨e.map k,e.mem.mpr kw,image_nat_add_l W Z e.map e.inj e.full real.1 (clock.2.1.input_mem_of_pairMember jv) add,
        image_successor_l (hEN:=Z.1) e.map e.inj e.full W.1 succ⟩
  let ρ : Env N 6 := ⟨fun j => [w,l,h,z,x,y].get j,fun _ => z⟩
  exact (gh_fixed_split W real clock zr xr yr).symm.trans
    ((ghFixedSplit_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
      ((delta0_image_l e.map e.inj e.full (ghFixedSplit_delta ..) ρ).trans
        ((ghFixedSplit_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).trans
          ((gh_fixed_split Z upper up (e.mem.mpr zr) (e.mem.mpr xr) (e.mem.mpr yr))))))

theorem coordinate_limit_image {w R κ E V : N.Domain} (ba : Baire_d I w R)
    (baE : Baire_d J (e.map w) (e.map R)) (sub : N.MemberSubset E R)
    (rel : N.IsSetRelation I V) (law : ScaleCoordinateLimit w κ E V) :
    ScaleCoordinateLimit (e.map w) (e.map κ) (e.map E) (e.map V) := by
  intro x a fx fa cv
  have subE := (image_subset_iff_l e.map e.inj e.full).mpr sub
  have aR : Fn0_d (e.map w) (e.map R) a :=
    fa.retarget_l fun i y iy => subE y (fa.bound_l iy).2
  obtain ⟨a₀,fa₀,ae⟩ := real_sequence_image_of_same_reals W Z e ba baE aR
  obtain ⟨x₀,xr,xe⟩ := (e.full R x).mp ((baE.2 x).mpr (fn0_function_l (ZF.modelsKP Z) fx))
  subst a x
  let rd := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have faU : Fn0_d w E a₀ := fa₀.retarget_l fun i y iy =>
    e.mem.mp (fa.bound_l ((rd i y a₀).mp iy)).2
  apply e.mem.mpr
  apply law x₀ a₀ (fn0_of_function_l (ZF.modelsKP W) ((ba.2 x₀).mp xr)) faU
  intro i iw
  obtain ⟨z,b,m,iz,bk,mw,tail⟩ := cv (e.map i) (e.mem.mpr iw)
  obtain ⟨z₀,_,rfl⟩ := (e.full w z).mp (fx.bound_l iz).2
  obtain ⟨b₀,bk',rfl⟩ := (e.full κ b).mp bk
  obtain ⟨m₀,mw',rfl⟩ := (e.full w m).mp mw
  refine ⟨z₀,b₀,m₀,(rd ..).mpr iz,bk',mw',?_⟩
  intro n nw mn y ny
  obtain ⟨g,yg,iy,ib⟩ := tail (e.map n) (e.mem.mpr nw)
    ((image_subset_iff_l e.map e.inj e.full).mpr mn) (e.map y) ((rd ..).mp ny)
  obtain ⟨u,g₀,ug,eu,rfl⟩ := (image_entries_l e.map e.full rel (e.map y) g).mp yg
  have eq := e.inj eu
  subst u
  exact ⟨g₀,ug,(rd ..).mpr iy,(rd ..).mpr ib⟩

set_predicate ScaleRowInput / scaleRowInput_m (w E V i z) in N using W,W.1,I :=
  ⟪∃ x ∈ E, ∃ y ∈ E, GhSplit(w,z,x,y) ∧ ∃ g h a b, rd_entry0_sat_l(x,g,V) ∧ rd_entry0_sat_l(y,h,V) ∧
    rd_entry0_sat_l(i,a,g) ∧ rd_entry0_sat_l(i,b,h) ∧ (a = b ∨ a ∈ b)⟫

theorem native_scale_same_vectors_eligible {w R κ S E V : N.Domain} (ba : Baire_d I w R)
    (baE : Baire_d J (e.map w) (e.map R)) (sub : N.MemberSubset E R)
    (space : N.IsFunctionSpace I S w κ) (vec : N.IsSetFunctionFromTo I V E S)
    (law : ScaleCoordinateLimit w κ E V)
    (trace : ∀ A, N.MemberSubset A R → UniversalBaire (M:=M) (e.map w) (e.map R) (e.map A)) :
    ∃ S' F Y, M.IsFunctionSpace J S' (e.map w) (e.map κ) ∧
      M.IsSetFunctionFromTo J (e.map V) (e.map E) S' ∧
      ScaleCoordinateLimit (e.map w) (e.map κ) (e.map E) (e.map V) ∧
      Fn0_d (e.map w) Y F ∧
      (∀ i A, Rd_entry_d i A F → M.MemberSubset A (e.map R) ∧ UniversalBaire (M:=M) (e.map w) (e.map R) A) ∧
      ∀ i A d x y g h a b, Rd_entry_d i A F → M.mem d (e.map R) → M.mem x (e.map E) → M.mem y (e.map E) →
        GhSplit Z (e.map w) d x y → Rd_entry_d x g (e.map V) → Rd_entry_d y h (e.map V) →
        Rd_entry_d i a g → Rd_entry_d i b h → (M.mem d A ↔ a=b ∨ M.mem a b) := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W R
  obtainₛ (point) f,fn,read := ⟪i ∈ w ↦ A ∈ P | ∀ z, z ∈ A ↔ z ∈ R ∧ ScaleRowInput(w,E,V,i,z)⟫ using I
  case value =>
    intro i iw
    obtainₛ A,cut := ⟪z ∈ R | ScaleRowInput(w,E,V,i,z)⟫ using I
    exact ⟨A,(pow A).mpr (fun z za => ((cut z).mp za).1),cut,fun B lawB =>
      W.1.eq_of_same_members _ _ (fun z => (cut z).trans (lawB z).symm)⟩
  obtain ⟨S',sp⟩ := ZF.exists_functionSpace Z J (e.map w) (e.map κ)
  let im {A X Y : N.Domain} (f : N.IsSetFunctionFromTo I A X Y) :=
    image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full f
  have bigFn := (fn0_of_function_l (ZF.modelsKP Z) (im vec)).retarget_l (C:=S') (fun i g ig => by
    obtain ⟨i₀,g₀,i₀g,rfl,rfl⟩ := (image_entries_l e.map e.full vec.1.1 i g).mp ig
    exact (sp _).mpr (im ((space _).mp (vec.output_mem_of_pairMember i₀g))))
  refine ⟨S',e.map f,e.map P,sp,fn0_function_l (ZF.modelsKP Z) bigFn,
    coordinate_limit_image W C e ba baE sub vec.1.1 law,fn0_of_function_l (ZF.modelsKP Z) (im fn),?_,?_⟩
  · intro i A ia
    obtain ⟨i₀,A₀,ii,rfl,rfl⟩ := (image_entries_l e.map e.full fn.1.1 i A).mp ia
    have aR := (pow _).mp (fn.output_mem_of_pairMember ii)
    exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr aR,trace _ aR⟩
  · intro i A d x y g h a b ia dr xe ye split xg yh ai bi
    obtain ⟨i₀,A₀,ia₀,rfl,rfl⟩ := (image_entries_l e.map e.full fn.1.1 i A).mp ia
    obtain ⟨d₀,dr₀,rfl⟩ := (e.full R d).mp dr
    obtain ⟨x₀,g₀,xg₀,rfl,rfl⟩ := (image_entries_l e.map e.full vec.1.1 x g).mp xg
    obtain ⟨y₀,h₀,yh₀,rfl,rfl⟩ := (image_entries_l e.map e.full vec.1.1 y h).mp yh
    have gf := (space _).mp (vec.output_mem_of_pairMember xg₀)
    have hf := (space _).mp (vec.output_mem_of_pairMember yh₀)
    obtain ⟨u,v,uv,ui,rfl⟩ := (image_entries_l e.map e.full gf.1.1 (e.map i₀) a).mp ai
    obtain ⟨u',v',u'v',u'i,rfl⟩ := (image_entries_l e.map e.full hf.1.1 (e.map i₀) b).mp bi
    have eq := e.inj ui
    have eq' := e.inj u'i
    subst u u'
    have xb := e.mem.mp xe
    have yb := e.mem.mp ye
    have spl := (split_move W C e ba baE dr₀ (sub _ xb) (sub _ yb)).mpr split
    refine e.mem.trans ?_
    have law₀ := ((read i₀ A₀).mp ia₀).2
    constructor
    · intro da
      obtain ⟨_,l,_,r,_,spl',g',h',c,t,lg,rh,ic,it,ct⟩ := (law₀ d₀).mp da
      obtain ⟨rfl,rfl⟩ := gh_split_eq W ba.1 spl' spl
      obtain rfl := vec.1.2 _ _ _ lg xg₀
      obtain rfl := vec.1.2 _ _ _ rh yh₀
      obtain rfl := gf.1.2 _ _ _ ic uv
      obtain rfl := hf.1.2 _ _ _ it u'v'
      exact ct.imp (fun sm => congrArg e.map (W.1.eq_of_same_members _ _ sm)) e.mem.mpr
    · intro le
      exact (law₀ d₀).mpr ⟨dr₀,x₀,xb,y₀,yb,spl,g₀,h₀,v,v',xg₀,yh₀,uv,u'v',le.imp (fun (q : e.map v=e.map v') (u₁ : N.Domain) => by rw [e.inj q]) e.mem.mp⟩

/-- Specialize eligibility to the actual full UB trace, with no
axiom that a native section or its comparison is UB. -/
theorem gh_any_native_trace_scale_eligible {w R Γ seed : M.Domain} (ba : Baire_d J w R)
    (top : TopGamma (M:=M) w R Γ) (tr : Trace (M:=M) R Γ) (t : Seed (M:=M) Γ R seed) :
    let D := relativeModel Z seed
    let V₀ := la_model_zf_l seed Z t.transitive
    let U := t.real Z
    ∃ w₀ : D.Domain, Baire_d (kp_pair_l (ZF.modelsKP V₀)) w₀ U ∧
      ∀ κ S E V : D.Domain, D.MemberSubset E U → D.IsOrdinal κ →
        D.IsFunctionSpace (kp_pair_l (ZF.modelsKP V₀)) S w₀ κ →
        D.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP V₀)) V E S →
        ScaleCoordinateLimit w₀ κ E V → GhIndividuallyUBScale C w R E.val := by
  intro D V₀ U
  let j := la_inner_l Z t.transitive
  let u : FullMap D M := ⟨Subtype.val,j.inj,j.full⟩
  obtain ⟨w₀,br⟩ := Wadge.reflect_reals Z V₀ j (r:=U) ba
  obtain rfl : w=u.map w₀ := ba.1.eq_l Z.1 (image_omega_kp_l u.map u.inj u.full V₀ (ZF.modelsKP Z) br.1)
  refine ⟨w₀,br,?_⟩
  intro κ S E V sub o sp vf lim
  obtain ⟨p,S',pr,tc,read⟩ := tr
  have seed' : Seed (M:=M) Γ R S' := ⟨p,fun x => (pr x).trans or_comm,tc⟩
  obtain rfl := t.unique Z seed'
  have trace' A (ar : D.MemberSubset A U) : UniversalBaire (M:=M) (u.map w₀) (u.map U) (u.map A) :=
    ((top _).mp ((read _).mpr ⟨(image_subset_iff_l u.map u.inj u.full).mpr ar,A.property⟩)).2
  obtain ⟨Y,F,Y',space,vect,law,comp⟩ := native_scale_same_vectors_eligible V₀ C u br ba sub sp vf lim trace'
  exact ⟨u.map κ,Y,u.map V,F,Y',(image_ordinal_kp_iff_l u.map u.inj u.full (ZF.modelsKP V₀) (ZF.modelsKP Z)).mp o,
    space,vect,law,comp⟩

#print axioms gh_any_native_trace_scale_eligible
#print axioms coordinate_limit_image
#print axioms native_scale_same_vectors_eligible
end UltimateL.Intro.RankMarker