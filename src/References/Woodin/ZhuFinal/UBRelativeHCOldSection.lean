import UBRelativeHCReadSection
import UBRelativeSectionCapture
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteCol
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N:Structure.{0}} (Z:M.Models ZF) (W:N.Models ZF) (e:FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
local_alias "J" => kp_pair_l K
local_alias "I" => kp_pair_l K0
set_option maxHeartbeats 6000000

/-- A same-real, all-ordinal submodel need not contain the outer section
or its whole enumeration. Each locally HC-valued section is nevertheless
equivalent modulo the cone to a literal section of the submodel. -/
theorem vp_outer_hc_section_capture {w R S D F B V X z:N.Domain} {U s:M.Domain}
    (ords:∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (real:Baire_d I w R) (upper:Baire_d J (e.map w) (e.map R))
    (ad:AD_d J)
    (space:RelDegreeSpace (e.map R) (e.map S) (e.map D))
    (law:RelMartin (e.map R) (e.map S) (e.map D) U)
    (ff:N.IsSetFunctionFromTo I F D B) (secs:RelSectionSet D F V X)
    (zero:∀ d a,Entry_d N d a F→N.mem z a) (zV:N.mem z V)
    (ssec:RelSection (e.map D) (e.map F) (e.map V) s)
    (loc:∀ o f g, (∀ i,¬M.mem i o)→Kc_index_d J (e.map w) f g→
      ∀ y,M.mem y (e.map R)→∀ d,RelDegree (e.map R) (e.map S) y d→
        ∃ a b,Entry_d M d a s∧M.mem b (e.map R)∧RelLe (e.map S) b y∧
          HCDecoded (M:=M) (e.map w) o f g b a) :
    ∃ h,N.mem h X ∧ RelSection (e.map D) (e.map F) (e.map V) (e.map h) ∧ RelEq U s (e.map h) := by
  obtain ⟨o,oe,ow⟩ := real.1.1.1
  have ee : ∀ i,¬ M.mem i (e.map o) := fun i io=>by
    obtain ⟨j,jo,_⟩ := (e.full o i).mp io; exact oe j jo
  obtain ⟨f,g,ix⟩ := kc_index_exists_l W real.1
  have bix := Kc_index_d.image_l W Z e.map e.inj e.full real.1 ix
  obtain ⟨T,words⟩ := ZF.fseq_space_exists_l J Z upper.1 (e.map w)
  obtain ⟨idx,num⟩ := gs_number_exists_l J Z upper.1 words
  obtain ⟨L,H,clock,uniform⟩ := relative_clock Z (S:=e.map S) upper.1
  obtain ⟨c,cr,code⟩ := vp_hc_strategy_code_exists Z upper ad space
    (fn0_function_l K ssec.1).1 words num clock uniform (loc _ _ _ ee bix)
  obtain ⟨c0,c0R,rfl⟩ := (e.full R c).mp cr
  obtain ⟨L0,L0R,rfl⟩ := (e.full R L).mp ((upper.2 L).mpr clock.left.1)
  obtain ⟨H0,H0R,rfl⟩ := (e.full R H).mp ((upper.2 H).mpr clock.right.1)
  have lf := (real.2 L0).mp L0R
  have hf := (real.2 H0).mp H0R
  obtain ⟨σ,dec⟩ := gs_decode_l J Z num.function.1 ((upper.2 (e.map c0)).mp cr)
  obtain ⟨σ0,rfl⟩ := strategy_from_real Z W e real.1 rfl words num ((real.2 c0).mp c0R) dec
  obtain ⟨h,hX,read⟩ := vp_hc_read_section_exists W (w:=w) (o:=o) (f:=f) (g:=g)
    (R:=R) (S:=S) (L:=L0) (H:=H0) (c:=c0) (σ:=σ0) ff secs zero zV
  have hs := (secs h).mp hX
  have hh := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full
    (fn0_function_l K0 hs.1)
  have hsec : RelSection (e.map D) (e.map F) (e.map V) (e.map h) := by
    refine ⟨fn0_of_function_l K hh,?_⟩
    intro d a v da dv
    obtain ⟨d0,v0,r,rfl,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full dv
    obtain ⟨i,a0,id,eq,rfl⟩ := image_entry_pull_l K0 Z.1 e.map e.inj e.full da
    have ei : i=d0 := e.inj eq
    subst i
    exact e.mem.mpr (hs.2 d0 a0 v0 id r)
  let D' := e.map D
  let h' := e.map h
  obtainₛ C,cl := ⟪d∈D' | ∃ a,entry_sat_l(d,a,s)∧entry_sat_l(d,a,h')⟫ using J
  have cu : M.mem C U := (law C).mpr ⟨fun d dc=>((cl d).mp dc).1,e.map c0,cr,fun y yR d cy degree=>by
    obtain ⟨a,ra,sa⟩ := vp_hc_read_complete Z upper words num clock uniform cr dec code yR cy degree
    have dD := (space d).mpr ⟨y,yR,degree⟩
    have aV := (fn0_function_l K ssec.1).output_mem_of_pairMember sa
    obtain ⟨d0,d0D,rfl⟩ := (e.full D d).mp dD
    obtain ⟨a0,a0V,rfl⟩ := (e.full V a).mp aV
    obtain ⟨b,bB,db⟩ := ff.2.2 d0 d0D
    have db' := (entry_image Z W e _ _ _).mp db
    have low := e.mem.mp (ssec.2 _ _ _ db' sa)
    have rr := (vp_hc_read_image_iff Z W e real ix lf hf ords).mpr ra
    have unique v (rv:VpHCReadValue W w o f g R S L0 H0 c0 σ0 d0 v) : v=a0 := by
      apply e.inj
      exact (fn0_function_l K ssec.1).1.2 _ _ _
        (vp_hc_read_sound Z upper num bix dec code ((vp_hc_read_image_iff Z W e real ix lf hf ords).mp rv)) sa
    have dh := (read d0 a0).mpr ⟨d0D,.inl ⟨a0V,⟨b,db,low⟩,rr,unique⟩⟩
    exact (cl (e.map d0)).mpr ⟨dD,e.map a0,sa,(entry_image Z W e _ _ _).mp dh⟩⟩
  exact ⟨h,hX,hsec,C,cu,fun d dc=>((cl d).mp dc).2⟩

#print axioms vp_outer_hc_section_capture
end UltimateL.HODSeat.RelativeDegree
