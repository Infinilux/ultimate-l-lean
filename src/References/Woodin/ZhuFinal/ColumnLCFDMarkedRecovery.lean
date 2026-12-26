import ColumnLCFDCodeCompare

namespace UltimateL.RouteLCFD
open YesMetaZFC.SetTheory Definitional.Project Internal InnerModel LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000

theorem lcfd_edge_value {D V E i j x y:M.Domain}
    (bij:M.IsSetBijectionFromTo I E D V) (ix:Rd_entry_d i x E) (jy:Rd_entry_d j y E) :
    LcfdEdge_d V E i j ↔ M.mem x y := by
  refine ⟨?_,fun h=>⟨x,bij.1.1.output_mem_of_pairMember ix,y,bij.1.1.output_mem_of_pairMember jy,ix,jy,h⟩⟩
  rintro ⟨u,_,v,_,iu,jv,h⟩
  obtain rfl:=bij.1.1.1.2 i u x iu ix
  obtain rfl:=bij.1.1.1.2 j v y jv jy
  exact h

theorem lcfd_ina_value {D V A E i x:M.Domain}
    (bij:M.IsSetBijectionFromTo I E D V) (ix:Rd_entry_d i x E) :
    LcfdInA_d A E i ↔ M.mem x A := by
  refine ⟨?_,fun h=>⟨x,h,ix⟩⟩
  rintro ⟨u,hu,iu⟩
  exact bij.1.1.1.2 i u x iu ix ▸ hu

/-- Two genuinely transitive marked portions have precisely the same
complete incoming name roster, membership, and predicate signs. The
actual inverse-name composition has full range and its transitive
collapse fixes every old member. -/
theorem lcfd_marked_recovery {D D' V Y A A' E E' W t ρ α:M.Domain}
    (ord:M.IsOrdinal α) (ρα:M.mem ρ α) (ta:M.mem t α)
    (aD:M.MemberSubset α D) (sub:M.MemberSubset D D')
    (bij:M.IsSetBijectionFromTo I E D V) (bij':M.IsSetBijectionFromTo I E' D' Y)
    (vt:M.TransitiveSet V) (yt:M.TransitiveSet Y)
    (tw:Rd_entry_d t W E) (mark:LcfdMark_d D V E t ρ) (mark':LcfdMark_d D' Y E' t ρ)
    (edge:∀i j,M.mem i α→M.mem j α→(LcfdEdge_d V E i j↔LcfdEdge_d Y E' i j))
    (ina:∀i,M.mem i α→(LcfdInA_d A E i↔LcfdInA_d A' E' i)) :
    M.MemberSubset W Y∧ ∀x,M.mem x W→(M.mem x A↔M.mem x A') := by
  obtain ⟨U,uV,tu,ut,bnd⟩:=mark
  have eq:=bij.1.1.1.2 t U W tu tw
  subst U
  obtain ⟨W',wY,tw',wt',bnd'⟩:=mark'
  have wsub:=vt W uV
  have wsub':M.MemberSubset W' Y:=yt W' wY
  obtain ⟨i',iv,ivread⟩:=ZF.exists_inverseBijectionWithPairs Z I bij'
  obtain ⟨q,cut⟩:=ZF.exists_restriction Z I i' W'
  have qr := cut.isSetFunctionFromTo iv.1.1 wsub'
  have qD : Fn0_d W' D q := (fn0_of_function_l K qr).retarget_l (fun x i xi=>by
    obtain ⟨hx,raw⟩:=(cut.2 x i).mp xi
    have ix := (ivread x i).mp raw
    have ir := bnd' i (bij'.1.1.input_mem_of_pairMember ix) x hx ix
    exact aD i (ord.transitive ρ ρα i ir))
  -- The domain bound is used in the object-model graph, not external choice.
  obtain ⟨f,ff,fr⟩:=ZF.exists_compositionFunction Z I (fn0_function_l K qD) bij.1.1
  have shared x y (xy:Rd_entry_d x y f) :
      ∃i,M.mem i ρ∧Rd_entry_d i x E'∧Rd_entry_d i y E := by
    obtain ⟨hx,i,xi,iy⟩:=(fr x y).mp xy
    have ix := (ivread x i).mp ((cut.2 x i).mp xi).2
    exact ⟨i,bnd' i (bij'.1.1.input_mem_of_pairMember ix) x hx ix,ix,iy⟩
  have aρ : M.MemberSubset ρ α:=ord.transitive.memberSubset ρα
  have into x y (xy:Rd_entry_d x y f) : M.mem y W := by
    obtain ⟨i,ir,ix,iy⟩:=shared x y xy
    have left := lcfd_edge_value Z bij iy tw
    have right := lcfd_edge_value Z bij' ix tw'
    exact left.mp ((edge i t (aρ i ir) ta).mpr (right.mpr (ff.input_mem_of_pairMember xy)))
  have onto y (hy:M.mem y W) : ∃x,Rd_entry_d x y f := by
    obtain ⟨i,iD,iy⟩:=bij.2 y (wsub y hy)
    have ir:=bnd i iD y hy iy
    obtain ⟨x,_,ix⟩:=bij'.1.1.2.2 i (sub i iD)
    have hx := (lcfd_edge_value Z bij' ix tw').mp
      ((edge i t (aρ i ir) ta).mp ((lcfd_edge_value Z bij iy tw).mpr hy))
    exact ⟨x,(fr x y).mpr ⟨hx,i,(cut.2 x i).mpr ⟨hx,(ivread x i).mpr ix⟩,iy⟩⟩
  have inj : M.IsSetInjectionFromTo I f W' W :=
    ⟨fn0_function_l K ((fn0_of_function_l K ff).retarget_l into),fun x y u xu yu=>by
      obtain ⟨i,_,ix,iu⟩:=shared x u xu
      obtain ⟨j,_,jy,ju⟩:=shared y u yu
      exact bij'.1.1.1.2 i x y ix (bij.1.2 i j u iu ju ▸ jy)⟩
  have rel x y u v (xu:Rd_entry_d x u f) (yv:Rd_entry_d y v f) : M.mem x y↔M.mem u v := by
    obtain ⟨i,ir,ix,iu⟩:=shared x u xu
    obtain ⟨j,jr,jy,jv⟩:=shared y v yv
    exact (lcfd_edge_value Z bij' ix jy).symm.trans
      ((edge i j (aρ i ir) (aρ j jr)).symm.trans (lcfd_edge_value Z bij iu jv))
  obtain ⟨ws,fixed⟩:=mem_embedding_fixed_l Z wt' inj rel ut onto
  refine ⟨fun x hx=>wsub' x (ws x hx),fun x hx=>?_⟩
  obtain ⟨i,ir,ix,ix'⟩:=shared x x (fixed x hx)
  exact (lcfd_ina_value Z bij ix').symm.trans ((ina i (aρ i ir)).trans (lcfd_ina_value Z bij' ix))

#print axioms lcfd_marked_recovery
end UltimateL.RouteLCFD
