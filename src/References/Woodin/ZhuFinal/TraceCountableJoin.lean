import UltimateL_WoodinGHCountableTraceStage
import UltimateL_WoodinTaggedCode
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.Sealing.Reduction UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}}
set_predicate NamedColumn / namedColumn_m (w R z i B T) in M :=
  ⟪∀ y, y ∈ T ↔ y ∈ R ∧ rd_entry0_sat_l(z,i,y) ∧ ∃ x ∈ B, Shift(w,y,x)⟫
set_predicate ColumnFrom / columnFrom_m (w R z H i T) in M :=
  ⟪∃ B, rd_entry0_sat_l(i,B,H) ∧ NamedColumn(w,R,z,i,B,T)⟫

theorem named_column_exists (Z : M.Models ZF) (w R z i B : M.Domain) :
    ∃ T, NamedColumn (M:=M) w R z i B T := by
  obtainₛ T,rd := ⟪y ∈ R | rd_entry0_sat_l(z,i,y) ∧ ∃ x ∈ B, Shift(w,y,x)⟫
  exact ⟨T,rd⟩

theorem true_column_named (Z : M.Models ZF) {w R z i B T G S : M.Domain}
    (s : Seed (M:=M) G R S) (ow : M.IsOrdinal w) (zw : M.mem z w) (iw : M.mem i w)
    (bn : La_d S B) (col : NamedColumn (M:=M) w R z i B T) : La_d S T := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  let u := la_inner_l Z s.transitive
  let e : FullMap L M := ⟨Subtype.val,u.inj,u.full⟩
  let v : L.Domain := ⟨w,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive ow⟩
  let a : L.Domain := ⟨z,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive (ow.mem zw)⟩
  let j : L.Domain := ⟨i,la_ordinal_l S (ZF.models_kpi_l Z) s.transitive (ow.mem iw)⟩
  let b : L.Domain := ⟨B,bn⟩
  let r := s.real Z
  obtain ⟨P,read⟩ := named_column_exists W v r a j b
  have eq : P.val=T := by
    apply Z.1.eq_of_same_members
    intro y
    constructor
    · intro yp
      obtain ⟨h,hp,rfl⟩ := (e.full P y).mp yp
      obtain ⟨hr,aj,k,kb,sh⟩ := (read h).mp hp
      exact (col h.val).mpr ⟨hr,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W))
        Z.1 a j h).mp aj,k.val,kb,(shift_image Z W u).mp sh⟩
    · intro yt
      obtain ⟨yr,zi,x,xb,sh⟩ := (col y).mp yt
      obtain ⟨h,hr,rfl⟩ := (e.full r y).mp yr
      obtain ⟨k,kb,rfl⟩ := (e.full b x).mp xb
      exact e.mem.mpr ((read h).mpr ⟨hr,(image_entry_iff_l e.map e.inj e.full
        (KP.exists_pair (ZF.modelsKP W)) Z.1 a j h).mpr zi,k,kb,(shift_image Z W u).mpr sh⟩)
  exact eq ▸ P.property

set_option maxHeartbeats 2000000 in
theorem trace_countable_tagged_join (C : M.Models ZFC) {w R z Γ S H Y : M.Domain}
    (real : Baire_d (pairs C) w R) (zero : ∀ k, ¬M.mem k z) (zw : M.mem z w)
    (top : TopGamma (M:=M) w R Γ) (trace : Trace (M:=M) R Γ) (s : Seed (M:=M) Γ R S)
    (family : Fn0_d w Y H) (br : ∀ i B, Rd_entry_d i B H → M.MemberSubset B R)
    (inD : ∀ i B, Rd_entry_d i B H → La_d S B) :
    ∃ E, M.MemberSubset E R ∧ La_d S E ∧ ∀ i B, Rd_entry_d i B H →
      (∀ y, M.mem y R → ∀ x, M.mem x R → Shift (M:=M) w y x → Rd_entry_d z i y →
        (M.mem y E ↔ M.mem x B)) ∧ Reduces (M:=M) w R B E := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z R
  obtainₛ G,gf,rows := ⟪i ∈ w ↦ T ∈ P | ColumnFrom(w,R,z,H,i,T)⟫ using (pairs C)
  case total =>
    intro i iw
    obtain ⟨B,_,ib⟩ := family.2.1 i iw
    obtain ⟨T,rd⟩ := named_column_exists Z w R z i B
    exact ⟨T,B,ib,rd⟩
  case unique =>
    rintro i _ T Q ⟨B,ib,bt⟩ ⟨A,ia,at'⟩
    obtain rfl := (fn0_function_l k family).1.2 i B A ib ia
    exact Z.1.eq_of_same_members T Q fun y=>(bt y).trans (at' y).symm
  case bound =>
    rintro i T _ ⟨_,_,t⟩
    exact (power T).mpr fun y yt=>((t y).mp yt).1
  obtainₛ E,union := ⟪y ∈ R | ∃ i T, rd_entry0_sat_l(i,T,G) ∧ y ∈ T⟫
  have es : M.MemberSubset E R := fun y ye=>((union y).mp ye).1
  have ord := real.1.isOrdinal k
  let L := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  let u := la_inner_l Z s.transitive
  let e : FullMap L M := ⟨Subtype.val,u.inj,u.full⟩
  let r := s.real Z
  obtain ⟨F,inj,idLaw⟩ := ZF.exists_identityBijection W (kp_pair_l (ZF.modelsKP W)) r
  have named : La_d S E := by
    apply gh_trace_countable_stage_union C real top trace s F.property r.property
      (image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair k) e.map e.inj e.full inj.1) _ 
      (fn0_of_function_l k gf) _ es
    · intro y
      constructor
      · exact fun h=>((union y).mp h).2
      · rintro ⟨i,T,it,yt⟩
        obtain ⟨_,_,_,rd⟩ := (rows i T).mp it
        exact (union y).mpr ⟨((rd y).mp yt).1,i,T,it,yt⟩
    · intro y yr
      obtain ⟨b,br,rfl⟩ := (e.full r y).mp yr
      obtain ⟨a,ar,ab⟩ := idLaw b br
      exact ⟨a.val,ar,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W))
        Z.1 a b F).mp ab⟩
    · intro i T it
      obtain ⟨iw,B,ib,rd⟩ := (rows i T).mp it
      exact true_column_named Z s ord zw iw (inD i B ib) rd
  refine ⟨E,es,named,?_⟩
  intro i B ib
  have iw := (family.bound_l ib).1
  have read y (yr : M.mem y R) x (xr : M.mem x R) (sh : Shift (M:=M) w y x)
      (edge : Rd_entry_d z i y) : M.mem y E ↔ M.mem x B := by
    constructor
    · intro ye
      obtain ⟨_,j,T,jt,yt⟩ := (union y).mp ye
      obtain ⟨_,A,ja,rd⟩ := (rows j T).mp jt
      obtain ⟨_,zj,k',ka,sh'⟩ := (rd y).mp yt
      obtain rfl := ((real.2 y).mp yr).1.2 z i j edge zj
      obtain rfl := (fn0_function_l k family).1.2 i B A ib ja
      obtain rfl := shift_unique Z real xr (br i B ib k' ka) sh sh'
      exact ka
    · intro xb
      obtain ⟨T,_,it⟩ := gf.2.2 i iw
      obtain ⟨_,A,ia,rd⟩ := (rows i T).mp it
      obtain rfl := (fn0_function_l k family).1.2 i B A ib ia
      exact (union y).mpr ⟨yr,i,T,it,(rd y).mpr ⟨yr,edge,x,xb,sh⟩⟩
  refine ⟨read,?_⟩
  obtain ⟨p,pm,pd⟩ := prefix_digit_map Z real zero iw
  refine ⟨p,pm,?_⟩
  intro x xr y yr xy
  obtain ⟨h,sh⟩ := pd x xr y yr xy
  exact (read y yr x xr sh h).symm

#print axioms trace_countable_tagged_join
end UltimateL.RouteOrdGame
