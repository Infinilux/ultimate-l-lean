import UltimateL_WoodinGHFamilyDomain

/-! Every OD transformation of a real-covered family into presentations
has a numbered output pool. The output tables need not be OD. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Intro.WeakCollapse
variable {w R θ P I D X F p T A E : M.Domain}
  (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
  (pt : M.mem P θ) (index : Fseq_space_d J w w I)

set_predicate GhOccurs / ghOccurs_m (T U) in M :=
  ⟪∃ F A s, rd_entry0_sat_l(F,A,T) ∧ rd_entry0_sat_l(s,U,A)⟫

set_predicate GhOutputs / ghOutputs_m (T E) in M :=
  ⟪∀ U, U ∈ E ↔ GhOccurs(T,U)⟫

variable {Y : M.Domain} (tf : Fn0_d X Y T)
    (out : ∀ F A, Rd_entry_d F A T → GhPresentation (M := M) w p I A)

include out index in
theorem gh_occurs_measure {U : M.Domain} (occ : GhOccurs (M := M) T U) :
    GhPoolMeasure (M := M) w p U := by
  obtain ⟨F,A,s,fa,su⟩ := occ
  obtain ⟨⟨_,fn⟩,rows,_⟩ := out F A fa
  obtain ⟨n,nw,sf⟩ := (index s).mp (fn.bound_l su).1
  exact ⟨n,nw,rows s n U nw (fn0_of_function_l K sf) su⟩

include real out index in
theorem gh_outputs (ot : Od_d T) :
    ∃ E, Od_d E ∧ GhOutputs (M := M) T E := by
  obtain ⟨B,bs⟩ := ZF.fseq_space_exists_l J Z real.1 p
  obtainₛ V,v := ⟪𝒫(B)⟫
  obtainₛ W,d := ⟪𝒫(V)⟫
  obtainₛ E,h := ⟪U ∈ W | GhOccurs(T,U)⟫
  have eq : GhOutputs (M := M) T E := by
    intro U
    refine (h U).trans ⟨And.right,fun hit => ⟨(d U).mpr ?_,hit⟩⟩
    obtain ⟨n,nw,L,ls,u,_⟩ := gh_occurs_measure Z index out hit
    intro C cu
    exact (v C).mpr fun r rc => (bs r).mpr
      ⟨n,nw,fn0_function_l K ((ls r).mp (u.1.1 C cu r rc))⟩
  refine ⟨E,?_,eq⟩
  let φ : UnarySchema 1 := ⟨closedₛ ghOutputs_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => T,fun _ => w⟩
  apply gh_od_from_parameters Z real.1 φ ρ (fun _ => ot)
  intro B'
  have sat : φ.denote ρ B' ↔ GhOutputs T B' := by
    simp only [φ,schema_read,ghOutputs_sat_l Z.1]
    rfl
  exact sat.trans ⟨fun h' => Z.1.eq_of_same_members B' E fun U => (h' U).trans (eq U).symm,
    fun e => e.symm ▸ eq⟩

include real index tf out in
theorem gh_outputs_cover (cover : GhPoolCover Z R X)
    (eq : GhOutputs (M := M) T E) : GhPoolCover Z R E := by
  obtain ⟨G,gf,surj⟩ := cover
  obtain ⟨H,unique,onto⟩ := gh_prefix_chart Z real index
  obtainₛ W,b := ⟪R ∪ E⟫
  obtainₛ L,rel,read := ⟪z,U ∈ W | ∃ x y F A s, GhSplit(w,z,x,y) ∧
    rd_entry0_sat_l(x,F,G) ∧ rd_entry0_sat_l(y,s,H) ∧
    rd_entry0_sat_l(F,A,T) ∧ rd_entry0_sat_l(s,U,A)⟫ using J
  refine ⟨L,⟨rel.1,?_⟩,?_⟩
  · intro z U V zu zv
    obtain ⟨_,_,x,y,F,A,s,k,xf,ys,fa,su⟩ := (read z U).mp zu
    obtain ⟨_,_,_,_,_,_,_,k',xf',ys',fa',sv⟩ := (read z V).mp zv
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 k k'
    obtain rfl := gf.2 _ _ _ xf xf'
    obtain rfl := unique _ _ _ ys ys'
    obtain rfl := (fn0_function_l K tf).1.2 _ _ _ fa fa'
    obtain ⟨_,af⟩ := (out _ _ fa).1
    exact (fn0_function_l K af).1.2 _ _ _ su sv
  · intro U ue
    obtain ⟨F,A,s,fa,su⟩ := (eq U).mp ue
    obtain ⟨_,af⟩ := (out F A fa).1
    obtain ⟨x,xr,xf⟩ := surj F (tf.bound_l fa).1
    obtain ⟨y,yr,ys⟩ := onto s (af.bound_l su).1
    obtain ⟨z,zr,k⟩ := gh_split_pair Z real xr yr
    exact ⟨z,zr,(read z U).mpr ⟨(b z).mpr (.inl zr),(b U).mpr (.inr ue),x,y,F,A,s,k,xf,ys,fa,su⟩⟩

include real ad dc th index tf out in
theorem gh_outputs_numbered (small : M.mem p θ) (ot : Od_d T) (cover : GhPoolCover Z R X) :
    ∃ E, GhNumbered Z θ E ∧ GhOutputs (M := M) T E := by
  obtain ⟨E,oe,eq⟩ := gh_outputs Z real index out ot
  obtain ⟨G,gf,onto⟩ := gh_outputs_cover Z real index tf out cover eq
  have each U (ue : M.mem U E) : Od_d U := by
    obtain ⟨n,nw,L,ls,u,c⟩ := gh_occurs_measure Z index out ((eq U).mp ue)
    exact gh_kunen_words Z real th small nw ls ad dc u c
  obtain ⟨β,H,bt,oh,bij⟩ := gh_pool_numbering Z real.1 oe each th gf onto
  exact ⟨E,⟨oe,β,bt,H,oh,bij⟩,eq⟩

#print axioms gh_occurs_measure
#print axioms gh_outputs
#print axioms gh_outputs_cover
#print axioms gh_outputs_numbered
end UltimateL.Intro.RankMarker
