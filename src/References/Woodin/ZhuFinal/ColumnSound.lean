import ColumnTree
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem input_row {w η Q T f g A F G S q r : M.Domain}
    (hw : M.IsOmega w) (idx : Kc_index_d I w f g) (rw : M.mem r w)
    (pQ : M.IsCartesianProduct I Q w η)
    (prod : M.IsCartesianProduct I A w Q) (fs : Fseq_space_d I w Q F)
    (gs : Fseq_space_d I w A G) (qf : M.IsSetFunctionFromTo I q w A)
    (qb : Branch_d G S q) (valid : ∀ s, M.mem s S → AllRows Z w Q T f g s) :
    ∃ t, Fn0_d w w t ∧ Tp_projection_d I w w Q F T t ∧
      ∀ j p, Rd_entry_d j p t ↔ M.mem j w ∧ Cell f g q r j p := by
  obtain ⟨b,bf,branch,br⟩ := row_branch Z hw idx rw prod fs gs qf qb valid
  obtainₛ (point) t,tf,law := ⟪j ∈ w ↦ p ∈ w | ∃ u α,
      rd_entry0_sat_l(j,u,b) ∧ kpair0_sat_l(u,p,α)⟫ using I
  case value =>
    intro j jw; obtain ⟨u,uq,ju⟩ := bf.2.2 j jw
    obtain ⟨p,pw,a,_,ua⟩ := (pQ u).mp uq
    refine ⟨p,pw,⟨u,a,ju,ua⟩,?_⟩
    rintro p' ⟨u',a',ju',ua'⟩
    obtain rfl := bf.1.2 j u u' ju ju'
    exact (kpair_injective_l M ua ua').1
  have proj : M.IsLeftFunctionProjection I t b w w :=
    ⟨tf,fun j p => ⟨fun jp => ((law j p).mp jp).2,fun h => (law j p).mpr
      ⟨h.elim fun _ h' => h'.elim fun _ hh => bf.input_mem_of_pairMember hh.1,h⟩⟩⟩
  refine ⟨t,fn0_of_function_l K tf,⟨b,bf,branch,proj⟩,fun j p => ?_⟩
  constructor
  · intro jp
    obtain ⟨jw,u,a,ju,ua⟩ := (law j p).mp jp
    exact ⟨jw,u,a,((br j u).mp ju).2,ua⟩
  · rintro ⟨jw,u,a,read,ua⟩
    exact (law j p).mpr ⟨jw,u,a,(br j u).mpr ⟨jw,read⟩,ua⟩

include Z in
theorem first_decode {w h f : M.Domain} (hf : Fn0_d w w h) (ff : Fn0_d w w f) :
    ∃ c, Fn0_d w w c ∧ ∀ j y, Rd_entry_d j y c ↔
      ∃ p, Rd_entry_d j p h ∧ Rd_entry_d p y f := by
  obtainₛ (point) c,cf,law := ⟪j ∈ w ↦ y ∈ w | ∃ p,
      rd_entry0_sat_l(j,p,h) ∧ rd_entry0_sat_l(p,y,f)⟫ using I
  case value =>
    intro j jw; obtain ⟨p,pw,jp⟩ := hf.2.1 j jw
    obtain ⟨y,yw,py⟩ := ff.2.1 p pw
    refine ⟨y,yw,⟨p,jp,py⟩,?_⟩
    rintro y' ⟨p',jp',py'⟩
    obtain rfl := (fn0_function_l K hf).1.2 j p p' jp jp'
    exact (fn0_function_l K ff).1.2 p y y' py py'
  exact ⟨c,fn0_of_function_l K cf,fun j y => (law j y).trans ⟨And.right,fun h' =>
    ⟨h'.elim fun _ a => (hf.bound_l a.1).1,h'⟩⟩⟩

theorem column_sound {w R η Q T z f g d e A F G S x P B : M.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g) (zw : M.mem z w)
    (dr : M.mem d R) (er : M.mem e R)
    (pQ : M.IsCartesianProduct I Q w η)
    (prod : M.IsCartesianProduct I A w Q) (fs : Fseq_space_d I w Q F)
    (gs : Fseq_space_d I w A G)
    (words : ∀ q, M.mem q S ↔ M.mem q G ∧ Guard z f g d e q ∧ AllRows Z w Q T f g q)
    (orig : ∀ y, Fn0_d w w y → (Tp_projection_d I w w Q F T y ↔ M.mem y B))
    (edge : ∀ a b, M.mem a R → M.mem b R →
      (Rd_entry_d a b P ↔ ∃ c, GhCodePair w f g a b c ∧ M.mem c B))
    (hit : Tp_projection_d I w w A G S x) : GhPackedPositiveColumn (M:=M) w R f g d P e x := by
  obtain ⟨q,qf,qb,xp⟩ := hit
  have guard := guard_branch Z real.1 gs qf qb (fun s ss => ((words s).mp ss).2.1)
  have get r (rw : M.mem r w) := input_row Z real.1 idx rw pQ prod fs gs qf qb
    (fun s ss => ((words s).mp ss).2.2)
  obtain ⟨h,hf,hh,hr⟩ := get z zw
  obtain ⟨c,cf,cr⟩ := first_decode Z hf idx.fst
  have cR := (real.2 c).mpr (fn0_function_l K cf)
  have pair0 : GhCodePair w f g c e h := by
    refine ⟨hf,?_⟩
    intro j jw a _ b _ p _ ja jb jp
    obtain ⟨p',jp',pa⟩ := (cr j a).mp ja
    obtain rfl := (fn0_function_l K hf).1.2 j p p' jp jp'
    exact ⟨pa,guard.1 j p b ((hr j p).mp jp).2 jb⟩
  refine ⟨c,cR,(edge c e cR er).mpr ⟨h,pair0,(orig h hf).mp hh⟩,?_⟩
  intro n nw i k ni nk ik
  obtain ⟨r,rn,rw⟩ := real.1.1.2 n nw
  obtain ⟨p,pf,ph,pr⟩ := get r rw
  obtain ⟨a,ar⟩ := gh_packed_row_exists Z real.1 idx
    (fn0_of_function_l K ((real.2 d).mp dr)) nw
  have aR := (real.2 a).mpr (fn0_function_l K ar.1)
  refine ⟨a,ar,(edge a c aR cR).mpr ⟨p,⟨pf,?_⟩,(orig p pf).mp ph⟩⟩
  intro j jw v vw b _ p' _ jv jb jp
  obtain ⟨l,_,ln,lj,lv⟩ := (ar.2 j jw v vw).mp jv
  obtain ⟨h',jh,hb⟩ := (cr j b).mp jb
  exact guard.2 n r i k j p' h' l v b rn ni nk ((xp.2 i k).mp ik)
    ((hr j h').mp jh).2 ((pr j p').mp jp).2 ln lj lv hb
#print axioms input_row
#print axioms column_sound
end UltimateL.RouteCol
