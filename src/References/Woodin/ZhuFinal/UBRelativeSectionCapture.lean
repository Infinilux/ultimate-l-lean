import UBRelativeSectionReaderTransfer
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 1900000

/-- Every outer ordinal section, bounded by the same actual local
cutoff and using the same old enumerations, has an old equivalent
section. The strategy may be chosen in the outer model, but its
real code and its canonical read are already in the inner model. -/
theorem outer_section_capture {w R S P D F G E Y V z B : N.Domain}
    {U g : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real : Baire_d I w R) (upper : Baire_d J (e.map w) (e.map R)) (ad : AD_d J)
    (cc : FilterZF.Cc_d (e.map w) (e.map D) U)
    (space : RelDegreeSpace (e.map R) (e.map S) (e.map D))
    (law : RelMartin (e.map R) (e.map S) (e.map D) U)
    (sub : M.MemberSubset (e.map G) (e.map R)) (pos : RelPositive (e.map R) (e.map S) (e.map G))
    (enum : M.IsSetFunctionFromTo J (e.map E) (e.map G) (e.map Y))
    (good : ∀ x a,Rd_entry_d x a (e.map E)→
      RelEnumWitness Z (e.map w) (e.map R) (e.map S) (e.map P) (e.map F) x a)
    (ff : N.IsSetFunctionFromTo I F D B) (zV : N.mem z V)
    (zero : ∀ d a,Rd_entry_d d a F→N.mem z a)
    (cover : ∀ d a v,Rd_entry_d d a (e.map F)→M.mem v a→M.mem v (e.map V))
    (gsec : RelSection (e.map D) (e.map F) (e.map V) g) :
    ∃ h,RelSection D F V h ∧ RelEq U g (e.map h) := by
  obtain ⟨T,words⟩ := ZF.fseq_space_exists_l J Z upper.1 (e.map w)
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z upper.1 words
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=e.map S) upper.1
  have Ff := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full ff
  obtain ⟨n,c,nw,cr,code⟩ := section_code_exists Z upper ad space law cc sub pos enum good Ff.1
    (fn0_function_l K gsec.1) (fun d v a dv da=>gsec.2 d a v da dv) words num clock uniform
  obtain ⟨n0,n0w,rfl⟩ := (e.full w n).mp nw
  obtain ⟨c0,c0r,rfl⟩ := (e.full R c).mp cr
  obtain ⟨L0,L0r,rfl⟩ := (e.full R L).mp ((upper.2 L).mpr clock.left.1)
  obtain ⟨H0,H0r,rfl⟩ := (e.full R H).mp ((upper.2 H).mpr clock.right.1)
  have lf := (real.2 L0).mp L0r
  have hf := (real.2 H0).mp H0r
  obtain ⟨σ,dec⟩ := gs_decode_l J Z num.function.1 ((upper.2 (e.map c0)).mp cr)
  obtain ⟨σ0,rfl⟩ := strategy_from_real Z W e real.1 rfl words num ((real.2 c0).mp c0r) dec
  obtain ⟨h,read⟩ := section_reader_exists W (w:=w) (R:=R) (S:=S) (E:=E)
    (L:=L0) (H:=H0) (σ:=σ0) (n:=n0) ff zV zero
  have readUp := section_reader_image Z W e ords real lf hf zV read
  have ef (x a : M.Domain) (xa : Rd_entry_d x a (e.map E)) : M.IsSetFunction J a :=
    by
    obtain ⟨_,_,_,_,_,fn,_⟩ := good x a xa
    exact fn.1
  exact ⟨h,read.1,section_reader_mod Z upper ad space law words num clock uniform cr dec
    enum.1 ef Ff gsec cover code readUp⟩

#print axioms outer_section_capture
end UltimateL.HODSeat.RelativeDegree
