import UltimateL_WoodinGHMarkedCarrierReflection
import UltimateL_WoodinGHOracleListDecoder
import UltimateL_WoodinGHIndexedGap

/-! Apply homogeneity to the reflected carrier's membership code *before*
reading its column. The carrier does not need continuously chosen names
for the literal reals. Its actual marked column is projective (with three
literal real parameters) in its membership code. No Suslin closure theorem
for arbitrary column maps, or for complements of projections, is used. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

private noncomputable def ghNamedLiteralColumn : Rt_form_m 4 :=
  .existsR (.conj (kc_rt_rename_m gh_row_real_t (fun j => [0,1,3,4].get j))
    (kc_rt_rename_m gh_real_edge_t (fun j => [0,2,3,4].get j)))

/-- Only the reals belonging to E need names. On a positive input the transitive closure of that one real is already contained in the carrier. -/
theorem gh_presented_supported_column {w R θ f g T F P B E e : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (wf : Wc_map_d R P T F) (support : M.MemberSubset E T)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)
    (br : M.MemberSubset B R) (pres : GhPresented Z w R θ B) (er : M.MemberSubset E R)
    (en : Rd_entry_d e E F) : GhPresented Z w R θ E := by
  let body (y u p q : M.Domain) := Rt_truth_d B R ghNamedLiteralColumn (fun j => [y,u,p,q].get j)
  have pc {a b c d} (na : GhRealName (M:=M) w a) (nb : GhRealName (M:=M) w b)
      (nc : GhRealName (M:=M) w c) (nd : GhRealName (M:=M) w d) :
      GhPointclass Z w R θ (fun z => body (a z) (b z) (c z) (d z)) := by
    exact gh_relative_projective_pointclass Z real ad dc th pres ghNamedLiteralColumn
      (fun z j => [a z,b z,c z,d z].get j)
      (Fin.cases na (Fin.cases nb (Fin.cases nc (Fin.cases nd (fun j => j.elim0)))))
  have ere := (wf.function.bound_l en).1
  have fr := (real.2 f).mpr (fn0_function_l K idx.fst)
  have gr := (real.2 g).mpr (fn0_function_l K idx.snd)
  obtain ⟨X,px,law⟩ := gh_pc_pin_three Z real ad dc th ere fr gr body @pc
  have choice := gh_choice_of_dc Z real.1 ⟨f,fr⟩ dc
  have hr y (yr : M.mem y R) : body y e f g ↔ M.mem y E := by
    let v : Fin 4 → M.Domain := fun j => [y,e,f,g].get j
    have row a (ar : M.mem a R) :
        Rt_truth_d B R (kc_rt_rename_m gh_row_real_t (fun j : Fin 4 => ([0,1,3,4] : List (Fin 5)).get j))
          (Fin.cases a v) ↔ GhRealRow Z w R P a y := by
      have eq : (Fin.cases a v : Fin 5 → M.Domain) ∘ (fun i : Fin 4 => ([0,1,3,4] : List (Fin 5)).get i) =
          fun j => [a,y,f,g].get j := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
      exact (kc_rt_rename_truth_l _ _ B R (Fin.cases a v)).trans ((Iff.of_eq (congrArg (Rt_truth_d B R gh_row_real_t) eq)).trans
        ((gh_four_real_truth_dc Z real dc idx br ar yr gh_row_hc_t).trans (gh_row_hc_truth Z real idx ar yr read)))
    have atom a (ar : M.mem a R) :
        Rt_truth_d B R (kc_rt_rename_m gh_real_edge_t (fun j : Fin 4 => ([0,2,3,4] : List (Fin 5)).get j))
          (Fin.cases a v) ↔ Rd_entry_d a e P := by
      have eq : (Fin.cases a v : Fin 5 → M.Domain) ∘ (fun i : Fin 4 => ([0,2,3,4] : List (Fin 5)).get i) =
          fun j => [a,e,f,g].get j := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
      exact (kc_rt_rename_truth_l _ _ B R (Fin.cases a v)).trans ((Iff.of_eq (congrArg (Rt_truth_d B R gh_real_edge_t) eq)).trans
        (gh_real_edge_exact Z real idx br read ar ere))
    constructor
    · rintro ⟨a,ar,rr,aa⟩
      have ay := gh_real_row_value Z wf (gh_forward_congr Z wf edge) ((row a ar).mp rr)
      exact (edge a e y E ay en).mp ((atom a ar).mp aa)
    · intro positive
      obtain ⟨W,h,tc,fn,onto,small⟩ := gh_real_tc_enumeration Z real yr
      obtain ⟨j,jw,jy⟩ := onto y tc.2.1
      obtain ⟨C,chart,lookup⟩ := gh_counted_chart_in_source Z choice tc.1
        (tc.2.2 T wf.transitive (support y positive)) fn onto wf edge
      obtain ⟨a,ar,ja⟩ := chart.names.2.2 j jw
      have rr : GhRealRow Z w R P a y := ⟨W,h,C,j,tc.1,small,chart,jy,ja⟩
      have ay := lookup j y a jy ja
      exact ⟨a,ar,(row a ar).mpr rr,(atom a ar).mpr ((edge a e y E ay en).mpr positive)⟩
  have sub : M.MemberSubset X R := by
    obtain ⟨_,_,_,_,_,_,d⟩ := px
    exact fun y h => ((d y).mp h).1
  have eq : X = E := Z.1.eq_of_same_members _ _ fun y => by
    by_cases yr : M.mem y R
    · exact (law y (fn0_of_function_l K ((real.2 y).mp yr))).trans (hr y yr)
    · exact ⟨fun a => (yr (sub y a)).elim,fun a => (yr (er y a)).elim⟩
  exact eq ▸ px

/-- A presented edge code of any fully named transitive carrier suffices
for every literal real column. The names f,g,e need not be OD. -/
theorem gh_presented_literal_carrier_column {w R θ f g T F P B E e : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (wf : Wc_map_d R P T F) (all : M.MemberSubset R T)
    (edge : ∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v))
    (read : ∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B)
    (br : M.MemberSubset B R) (pres : GhPresented Z w R θ B) (er : M.MemberSubset E R)
    (en : Rd_entry_d e E F) : GhPresented Z w R θ E :=
  gh_presented_supported_column Z real ad dc th idx wf (fun y h => all y (er y h))
    edge read br pres er en

/-- Coding convention for the Suslin/co-Suslin pointclass: an ordinary
ordinal-alphabet tree for the set and another one for its literal complement. -/
def GhTwoSuslin (w R B : M.Domain) : Prop :=
  M.MemberSubset B R ∧ ∃ N α β, (∀ y, M.mem y N ↔ M.mem y R ∧ ¬ M.mem y B) ∧
    M.IsOrdinal α ∧ GhOrdinaryProjection Z w α B ∧ M.IsOrdinal β ∧ GhOrdinaryProjection Z w β N

/-- Bounded witness reflection into Steel–Trang coded transitive carriers.
Only the membership edge code needs to be Suslin/co-Suslin, not the
surjection from names to values. A carrier may use redundant real names. -/
def GhSCSCarrierReflection (w R x f g : M.Domain) : Prop :=
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  ∀ p : Formula 1 5, p.FreeClosed → p.IsDelta0 → (∃ H, Formula.satisfies (env.push H) p) →
    ∃ H T P F B, Formula.satisfies (env.push H) p ∧ M.mem H T ∧ Wc_map_d R P T F ∧
      (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧ ∃ c, GhCodePair w f g a b c ∧ M.mem c B) ∧
      GhTwoSuslin Z w R B

set_option maxHeartbeats 1800000 in
theorem gh_presented_marked_of_carrier_reflection {w R x f g θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (reflection : GhSCSCarrierReflection Z w R x f g)
    (martin : ∀ B, GhTwoSuslin Z w R B → GhPresented Z w R θ B)
    (start : ∃ E, M.MemberSubset E R ∧ GhFixedGoal (M:=M) x f g E R) :
    ∃ E, GhFixedGoal (M:=M) x f g E R ∧ GhPresented Z w R θ E := by
  let env : Env M 4 := ⟨fun j => [R,x,f,g].get j,fun _ => R⟩
  let p : Formula 1 5 := ghMarkedCapsule_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have rd H : Formula.satisfies (env.push H) p ↔ GhMarkedCapsule (M:=M) H R x f g :=
    ghMarkedCapsule_sat_l Z (env.push H) .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
  have ex : ∃ H, Formula.satisfies (env.push H) p := by
    obtain ⟨E,er,pass⟩ := start
    obtainₛ N,nr := ⟪a ∈ R | a ∉ E⟫
    obtainₛ H,two := ⟪{E,N}⟫
    exact ⟨H,(rd H).mpr ⟨E,(two E).mpr (.inl rfl),N,(two N).mpr (.inr rfl),er,
      (fun a an => ((nr a).mp an).1),(fun a ar => (nr a).trans (and_iff_right ar)),pass⟩⟩
  obtain ⟨H,T,P,F,B,hp,ht,wf,edge,read,trees⟩ := reflection p
    (ghMarkedCapsule_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl) (gh_marked_capsule_bounded ..) ex
  obtain ⟨E,eh,N,nh,er,_nr,comp,pass⟩ := (rd H).mp hp
  have et := wf.transitive H ht E eh
  have nt := wf.transitive H ht N nh
  have all y (yr : M.mem y R) := Classical.byCases (p:=M.mem y E) (fun h => wf.transitive E et y h)
    (fun h => wf.transitive N nt y ((comp y yr).mpr h))
  obtain ⟨e,_,en⟩ := wf.onto E et
  exact ⟨E,pass,gh_presented_literal_carrier_column Z real ad dc th idx wf all edge read trees.1 (martin B trees) er en⟩

/-- The two outstanding inputs are invoked on the UB-generated relatives;
the loss of that provenance in the smaller abstract GhIndexedGap is avoided. -/
theorem gh_separation_of_scs_carrier_martin
    (reflects : GhForRelative fun {M} Z R => ∀ w x f g,
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → M.mem x R →
      Kc_index_d (kp_pair_l (ZF.modelsKP Z)) w f g → GhSCSCarrierReflection Z w R x f g)
    (martin : GhForRelative fun Z R => ∀ w θ,
      Baire_d (kp_pair_l (ZF.modelsKP Z)) w R → AD_d (kp_pair_l (ZF.modelsKP Z)) →
      Dc_d (kp_pair_l (ZF.modelsKP Z)) w → Theta (kp_pair_l (ZF.modelsKP Z)) R θ →
      ∀ B, GhTwoSuslin Z w R B → GhPresented Z w R θ B) :
    Derives ultimateZFC (negative traceSentence) := by
  apply gh_separation_of_no_unpresented_tests
  rintro ⟨V,C,cnt,tr,u,w,R,Γ,A,S,real,top,ag,t,d,k,_,_,_,v,r,P,low,read,_,ne,up,θ,th,all⟩
  let D := ZFC.models_zf_l C
  let Z := la_model_zf_l S D t.transitive
  let L := relativeModel D S
  let U := t.real D
  let HZ := ZFC.models_zf_l (hod_zfc Z)
  obtain ⟨sub,ub⟩ := (top A).mp ag
  obtain ⟨x,xp⟩ := ne
  obtain ⟨f,g,idx⟩ := kc_index_exists_l (ZFC.models_zf_l k) low.1
  have lower := cut_baire_up HZ d (ZFC.models_zf_l k) low
  let i := ghHodIncl Z
  let inc : FullMap (d.model HZ) (hod_model_l Z) := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    rank_inclusion (v_transitive_l _ d.rank) d.ne⟩
  have mid := idx.image_l (ZFC.models_zf_l k) HZ inc.map inc.inj inc.full low.1
  have high := mid.image_l HZ Z i.map i.inj i.full lower.1
  have xr : L.mem x.val.val U := real_image Z i.inj i.full HZ lower up (x:=x.val) ((read x).mp xp).1
  have ad := gh_trace_ad V C cnt u.woodins tr real sub ub t
  have dc := gh_relative_dc C real sub t _ up.1
  obtain ⟨start,miss⟩ := all x xp f g idx
  obtain ⟨E,pass,pres⟩ := gh_presented_marked_of_carrier_reflection Z up ad dc th high
    (reflects V C cnt u.woodins real sub ub t _ _ _ _ up xr high)
    (martin V C cnt u.woodins real sub ub t _ θ up ad dc th) start
  exact miss decode decode_closed E pass pres

#print axioms gh_presented_literal_carrier_column
#print axioms gh_presented_marked_of_carrier_reflection
#print axioms gh_separation_of_scs_carrier_martin
#print axioms gh_presented_supported_column
end UltimateL.Intro.RankMarker
