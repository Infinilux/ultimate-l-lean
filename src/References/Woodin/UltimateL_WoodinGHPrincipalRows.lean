import UltimateL_WoodinGHColumnUB

/-! Principal measure rows can be built and checked from an actual
common witness function. This construction does not assume the
existence or ordinal definability of any measure system. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhPrincipal / ghPrincipal_m (X r U) in M :=
  ⟪∀ E, E ∈ U ↔ E ⊆ X ∧ r ∈ E⟫

include Z in
theorem gh_principal_exists {X r : M.Domain} :
    ∃ U, GhPrincipal X r U := by
  obtainₛ U,read := ⟪E ∈ 𝒫(X) | r ∈ E⟫
  exact ⟨U,read⟩

include Z in
theorem gh_principal_complete {X r U : M.Domain} (rX : M.mem r X)
    (law : GhPrincipal X r U) : Maximal_d (ℳ := M) X U ∧ ∀ k, Ed_complete_d k X U := by
  obtain ⟨B,b⟩ := KP.exists_singleton K r
  have sub : M.MemberSubset B X := fun a h => ((b a).mp h).symm ▸ rX
  have rb : M.mem r B := (b r).mpr rfl
  have bU : M.mem B U := (law B).mpr ⟨sub,rb⟩
  have u : IsFilter_d (ℳ := M) X U :=
    ⟨fun A h => ((law A).mp h).1,(law X).mpr ⟨fun _ h => h,rX⟩,
      fun A C h ac cx => (law C).mpr ⟨cx,ac r ((law A).mp h).2⟩,
      fun A C aU cU => ⟨B,bU,fun a h => ((b a).mp h).symm ▸ ((law A).mp aU).2,
        fun a h => ((b a).mp h).symm ▸ ((law C).mp cU).2⟩⟩
  refine ⟨⟨u,fun A aU => ⟨r,((law A).mp aU).2⟩,?_⟩,?_⟩
  · intro G g proper inc A aG
    obtain ⟨C,cG,ca,cb⟩ := g.2.2.2 A B aG (inc B bU)
    obtain ⟨y,yc⟩ := proper C cG
    have eq := (b y).mp (cb y yc)
    exact (law A).mpr ⟨g.1 A aG,eq ▸ ca y yc⟩
  · intro k μ _ F fn
    obtainₛ A,read := ⟪a ∈ X | Ed_all_d(μ,U,F,a)⟫
    have rr : M.mem r A := (read r).mpr ⟨rX,fun i _ E eU _ => ((law E).mp eU).2⟩
    exact ⟨A,(law A).mpr ⟨fun a ha => ((read a).mp ha).1,rr⟩,read⟩

set_predicate GhPrincipalRow / ghPrincipalRow_m (w p b s U) in M :=
  ⟪∃ n ∈ w, ∃ X r, Fn0_d(n,w,s) ∧ Rq_words_d(n,p,X) ∧
    Fn0_d(n,p,r) ∧ r ⊆ b ∧ GhPrincipal(X,r,U)⟫

set_predicate GhPrincipalTable / ghPrincipalTable_m (w p b A F) in M :=
  ⟪∀ q, q ∈ F ↔ ∃ s ∈ A, ∃ U, GhPrincipalRow(w,p,b,s,U) ∧ kpair0_sat_l(q,s,U)⟫

include Z in
private theorem gh_principal_row_unique {w p b s U V : M.Domain}
    (bf : Fn0_d w p b) (u : GhPrincipalRow w p b s U) (v : GhPrincipalRow w p b s V) :
    U = V := by
  obtain ⟨n,nw,X,r,sf,xr,rf,rb,up⟩ := u
  obtain ⟨m,mw,Y,t,sf',yr,tf,tb,vp⟩ := v
  obtain rfl : n = m := Structure.IsDomainOf.eq Z.1
    (fn0_function_l K sf).2.1 (fn0_function_l K sf').2.1
  have xy := Z.1.eq_of_same_members X Y fun a => (xr a).trans (yr a).symm
  subst Y
  obtain rfl : r = t := ((ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr rb).eq Z.1
    ((ds_restrict_iff_l J (fn0_function_l K tf) (fn0_function_l K bf).1).mpr tb)
  exact Z.1.eq_of_same_members U V (fun a => (up a).trans (vp a).symm)

set_option maxHeartbeats 500000 in
include Z in
theorem gh_principal_actual_table {w p b A : M.Domain}
    (hw : M.IsOmega w) (bf : Fn0_d w p b)
    (indices : Fseq_space_d J w w A) :
    ∃ D F, Fn0_d A D F ∧ GhPrincipalTable w p b A F ∧
      ∀ s U, Rd_entry_d s U F ↔ M.mem s A ∧ GhPrincipalRow w p b s U := by
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw p
  obtainₛ B,bB := ⟪𝒫(G)⟫
  obtainₛ D,dD := ⟪𝒫(B)⟫
  obtainₛ (point) F,ff,read := ⟪s ∈ A ↦ U ∈ D | GhPrincipalRow(w,p,b,s,U)⟫ using J
  case value =>
    intro s sA
    obtain ⟨n,nw,sf⟩ := (indices s).mp sA
    obtain ⟨r,rf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
    have rb := (ds_restrict_iff_l J rf (fn0_function_l K bf).1).mp cut
    obtain ⟨X,xr⟩ := ZF.exists_functionSpace Z J n p
    have xf := (rq_words_l Z).mpr xr
    obtain ⟨U,up⟩ := gh_principal_exists Z (X := X) (r := r)
    have uD : M.mem U D := (dD U).mpr fun E eU => (bB E).mpr fun t tE =>
      (gs t).mpr ⟨n,nw,(xr t).mp (((up E).mp eU).1 t tE)⟩
    have row : GhPrincipalRow w p b s U := ⟨n,nw,X,r,fn0_of_function_l K sf,xf,
      fn0_of_function_l K rf,rb,up⟩
    exact ⟨U,uD,row,fun V h => gh_principal_row_unique Z bf row h⟩
  have law s U : Rd_entry_d s U F ↔ M.mem s A ∧ GhPrincipalRow w p b s U := read s U
  refine ⟨D,F,fn0_of_function_l K ff,?_,law⟩
  intro q
  constructor
  · intro qF
    obtain ⟨s,sA,U,_,pair⟩ := (fn0_of_function_l K ff).1 q qF
    exact ⟨s,sA,U,((law s U).mp ⟨q,pair,qF⟩).2,pair⟩
  · rintro ⟨s,sA,U,row,pair⟩
    obtain ⟨q',pq',q'F⟩ := (law s U).mpr ⟨sA,row⟩
    exact kpair_unique_l M Z.1 pq' pair ▸ q'F

include Z in
theorem gh_principal_table_od {w p b A F : M.Domain} (hw : M.IsOmega w)
    (op : Od_d p) (ob : Od_d b) (oA : Od_d A)
    (read : GhPrincipalTable w p b A F) : Od_d F := by
  let ψ : UnarySchema 4 :=
    ⟨closedₛ ghPrincipalTable_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  let ρ : Env M 4 := ⟨fun i => [w,p,b,A].get i,fun _ => w⟩
  apply (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
  refine ob_closed_l Z w ψ ρ (Fin.cases (ob_ordinal_l Z w (hw.isOrdinal K))
    (Fin.cases (ob_of_od_l Z w op) (Fin.cases (ob_of_od_l Z w ob)
      (Fin.cases (ob_of_od_l Z w oA) (fun i => i.elim0))))) ?_
  intro G
  have law : ψ.denote ρ G ↔ GhPrincipalTable w p b A G := by
    simp only [ψ,schema_read,ghPrincipalTable_sat_l Z.1]
    rfl
  exact law.trans ⟨fun h => Z.1.eq_of_same_members G F (fun q => (h q).trans (read q).symm),
    fun e => e.symm ▸ read⟩

#print axioms gh_principal_complete
#print axioms gh_principal_actual_table
#print axioms gh_principal_table_od
end UltimateL.Intro.RankMarker
