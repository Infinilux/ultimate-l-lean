import UltimateL_WoodinGHSteelTowerRealNames
import YesMetaZFC.Model.Forcing.Functions.Surjection

/-! Bounding the possible old letters of a small family of actual
branch names. A row's function law is used only below its own
condition, not above it. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

set_predicate SteelDecidedLetter / steelDecidedLetter_m (w P U b N k y) in M using Z.1 :=
  ⟪∃ l ∈ N, ∃ i ∈ w, ∃ p ∈ P, ∃ t a f,
    kpair0_sat_l(l,a,f) ∧ kpair0_sat_l(t,i,p) ∧ kpair0_sat_l(k,l,t) ∧
    below_sat_l(P,U,P,p,a) ∧ old_value_sat_l(P,U,P,b,f,p,i,y)⟫

include C in
/-- Project no functional behavior above a branch's accepted condition.
All letters of the row are indexed by (name, coordinate, condition). -/
theorem steel_branch_abc_bound {w δ P U b N Y c d : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w δ) (ord : Cond_order_d M P U P)
    (bp : M.mem b P) (ps : M.CardinalLessOrEqual I P δ)
    (ns : M.CardinalLessOrEqual I N δ)
    (typed : ∀ l, M.mem l N → ∃ a f, KPair_d M l a f ∧ Below_d M P U P a b ∧
      Fn_name_d M P U P a c d f) :
    ∃ L, M.MemberSubset L Y ∧ M.CardinalLessOrEqual I L δ ∧
      ∀ l a f i p y, M.mem l N → KPair_d M l a f → M.mem i w →
        Below_d M P U P p a → M.mem y Y → Old_value_d M P U P b f p i y → M.mem y L := by
  have wsmall := inf.2
  obtainₛ WP,wp := ⟪w × P⟫ using I
  obtainₛ B,box := ⟪N × WP⟫ using I
  have wps := ZF.infinite_product_l I Z hw inf wsmall ps wp
  have bs := ZF.infinite_product_l I Z hw inf ns wps box
  obtainₛ L,ld := ⟪y ∈ Y | ∃ k ∈ B, SteelDecidedLetter(w,P,U,b,N,k,y)⟫
  obtainₛ D,dd := ⟪k ∈ B | ∃ y ∈ Y, SteelDecidedLetter(w,P,U,b,N,k,y)⟫
  let φ : BinarySchema 5 := ⟨closedₛ steelDecidedLetter_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [w,P,U,b,N].get i,fun _ => w⟩
  have read k τ : φ.denote ρ k τ ↔ SteelDecidedLetter w P U b N k τ := by
    simp only [φ,schema_eval]
    rw [steelDecidedLetter_sat_l C] <;> first | rfl | exact C
  have one k y z (a : SteelDecidedLetter w P U b N k y)
      (b' : SteelDecidedLetter w P U b N k z) : y = z := by
    obtain ⟨l,ln,i,iw,p,pp,t,a,f,lf,ip,lt,pa,fy⟩ := a
    obtain ⟨l',_,i',_,p',_,t',a',f',lf',ip',lt',_,fz⟩ := b'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M lt lt'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ip ip'
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M lf lf'
    obtain ⟨q,g,lq,qb,fn⟩ := typed l ln
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M lf lq
    exact old_value_unique_l ord Z fn qb.1 bp pa (below_trans_l ord bp pa qb) fy fz
  obtain ⟨F,ff,fr⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ
    (source:=D) (fun k kd => by
      obtain ⟨_,y,_,ky⟩ := (dd k).mp kd
      exact ⟨y,(read _ _).mpr ky⟩)
    (fun k _ y z ky kz => one k y z ((read _ _).mp ky) ((read _ _).mp kz))
    (target:=L) (fun k y kd ky => by
      obtain ⟨kb,z,zy,kz⟩ := (dd k).mp kd
      exact (ld y).mpr ⟨(one k y z ((read _ _).mp ky) kz).symm ▸ zy,k,kb,(read _ _).mp ky⟩)
  obtain ⟨i,ii⟩ := ZFC.surjection_bound_l I C ff (fun y ly => by
    obtain ⟨yy,k,kb,ky⟩ := (ld y).mp ly
    exact ⟨k,(dd k).mpr ⟨kb,y,yy,ky⟩,(fr _ _).mpr ⟨(dd k).mpr ⟨kb,y,yy,ky⟩,(read _ _).mpr ky⟩⟩)
  obtain ⟨j,jj⟩ := ZF.exists_inclusionInjection Z I (fun k kd => ((dd k).mp kd).1)
  obtain ⟨f,fi⟩ := bs
  obtain ⟨g,gi⟩ := ZF.exists_compositionInjection Z I ii jj
  refine ⟨L,fun y ly => ((ld y).mp ly).1,ZF.exists_compositionInjection Z I gi fi,?_⟩
  intro l a f i p y ln lp iw pa yy val
  obtain ⟨t,ip⟩ := I.total i p
  obtain ⟨k,lt⟩ := I.total l t
  exact (ld y).mpr ⟨yy,k,(box _).mpr ⟨l,ln,t,(wp _).mpr ⟨i,iw,p,pa.1,ip⟩,lt⟩,
    l,ln,i,iw,p,pa.1,t,a,f,lp,ip,lt,pa,val⟩

section Actual
variable {w P U b N Y L : M.Domain} (ord : Cond_order_d M P U P)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l ord Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)

include C ord g in
/-- The same bounded alphabet contains every real letter of every
selected branch name in every generic containing its certified condition. -/
theorem steel_actual_branch_letters (hb : G b)
    (land : ∀ l a f i p y, M.mem l N → KPair_d M l a f → M.mem i w →
        Below_d M P U P p a → M.mem y Y → Old_value_d M P U P b f p i y → M.mem y L)
    {a f l : M.Domain} (ga : G a) (ln : M.mem l N) (lp : KPair_d M l a f)
    (e : FullMap M E) (ground : ∀ z, Gval_d M P U P G z (e.map z))
    {h : E.Domain} (value : Qval_d M P U P G f h) (fn : Fn0_d (e.map w) (e.map Y) h) :
    Fn0_d (e.map w) (e.map L) h := by
  obtain ⟨k,ck,kfull,ki⟩ := check_map_l ord Z g hb
  have ke : k = e.map := funext fun x =>
    (gval_check_map_l ord Z g hb k ck x (e.map x)).mp (ground x)
  subst k
  have bound {i y : E.Domain} (iy : Rd_entry_d i y h) : E.mem y (e.map L) := by
    have ev := fn.bound_l iy
    obtain ⟨i',iw,rfl⟩ := (e.full _ _).mp ev.1
    obtain ⟨y',yy,rfl⟩ := (e.full _ _).mp ev.2
    obtain ⟨t,ct,nt,_⟩ := zf_check_l M Z (g.proper _ hb).1 i'
    obtain ⟨u,cu,nu,_⟩ := zf_check_l M Z (g.proper _ hb).1 y'
    obtain ⟨p,gp,force⟩ := (rel_force_truth_l ord Z g (ck _ _ ct) (ck _ _ cu) value).mpr iy
    obtain ⟨q,gq,qp,qa⟩ := g.directed p a gp ga
    have qd := g.proper _ gq
    have qpa : Below_d M P U P q a := ⟨qd.1,qd.2,qa⟩
    have lift := (rel_force_regular_l ord Z (qval_name_l value) nt nu).1
      p q (g.proper _ gp).1 ⟨qd.1,qd.2,qp⟩ force
    exact e.mem.mpr (land l a f i' q y' ln lp iw qpa yy ⟨t,ct,u,cu,lift⟩)
  constructor
  · intro p ph
    obtain ⟨i,iw,y,_,pair⟩ := fn.1 p ph
    exact ⟨i,iw,y,bound ⟨p,pair,ph⟩,pair⟩
  · constructor
    · intro i iw
      obtain ⟨y,_,edge⟩ := fn.2.1 i iw
      exact ⟨y,bound edge,edge⟩
    · intro i iw y yl z zl iy iz
      exact fn.2.2 _ iw _ (fn.bound_l iy).2 _ (fn.bound_l iz).2 iy iz
end Actual
#print axioms steel_branch_abc_bound
#print axioms steel_actual_branch_letters
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
