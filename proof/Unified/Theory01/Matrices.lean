import Unified.Theory01.Positions

/-! The count and first 17 interval records of Block 6, including the
intervals not touched by this panel. -/
namespace Theory01.Panel49
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
deriving instance DecidableEq for Band

def interval1 : Band :=
  ⟨⟨1,by decide⟩,"01h1o1D",0,1,43,50,
   [("11YWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20YzXWesji41ZWpfdlvZ5",⟨#[-1891159999775,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("17YWpfdlvZ5",⟨#[0,0,0,0,0,0,0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26YzXWesji47ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-1891159999775,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YWpfdlvZ57ZWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40YzXWesji41ZWpfdlvZ56XzXWesji47YWpfdlvZ5",⟨#[-1891159999775,2199023255552,0,0,0,0,1891159999774,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,0,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29YzXWesji4AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-1891159999775,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YWpfdlvZ5AZWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,0,0,0,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40YzXWesji41ZWpfdlvZ59XzXWesji4AYWpfdlvZ5",⟨#[-1891159999775,2199023255552,0,0,0,0,0,0,0,1891159999774,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("12YWpfdlvZ5",⟨#[0,0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YzXWesji42ZWpfdlvZ5",⟨#[0,-1891159999775,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YzXWesji42ZWpfdlvZ5",⟨#[0,-1891159999775,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval3 : Band :=
  ⟨⟨3,by decide⟩,"01h1j6D",0,1,43,200,
   [("11YWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20lclsmigY11ZWpfdlvZ5",⟨#[-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("17YWpfdlvZ5",⟨#[0,0,0,0,0,0,0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26lclsmigY17ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YWpfdlvZ57ZWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40lclsmigY11ZWpfdlvZ56kclsmigY17YWpfdlvZ5",⟨#[-472789999944,2199023255552,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,0,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29lclsmigY1AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21YWpfdlvZ5AZWpfdlvZ5",⟨#[0,-2199023255552,0,0,0,0,0,0,0,0,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40lclsmigY11ZWpfdlvZ59kclsmigY1AYWpfdlvZ5",⟨#[-472789999944,2199023255552,0,0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("12YWpfdlvZ5",⟨#[0,0,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21lclsmigY12ZWpfdlvZ5",⟨#[0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21lclsmigY12ZWpfdlvZ5",⟨#[0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval4 : Band :=
  ⟨⟨4,by decide⟩,"h1j6h1a5D",43,200,43,160,
   [("20kclsmigY11YWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20xtZbrtyg11ZWpfdlvZ5",⟨#[-590987499930,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26kclsmigY17YWpfdlvZ5",⟨#[0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26xtZbrtyg17ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-590987499930,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ56lclsmigY17ZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40xtZbrtyg11ZWpfdlvZ56wtZbrtyg17YWpfdlvZ5",⟨#[-590987499930,2199023255552,0,0,0,0,590987499929,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29kclsmigY1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29xtZbrtyg1AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-590987499930,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ59lclsmigY1AZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40xtZbrtyg11ZWpfdlvZ59wtZbrtyg1AYWpfdlvZ5",⟨#[-590987499930,2199023255552,0,0,0,0,0,0,0,590987499929,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21kclsmigY12YWpfdlvZ5",⟨#[0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21xtZbrtyg12ZWpfdlvZ5",⟨#[0,-590987499930,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30gXceifc91jWqydcfk22ZWpfdlvZ5",⟨#[127062312484,-1063777499874,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval5 : Band :=
  ⟨⟨5,by decide⟩,"h1a5a4xCD",43,160,129,400,
   [("20wtZbrtyg11YWpfdlvZ5",⟨#[590987499929,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20egtovZmp11ZWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26wtZbrtyg17YWpfdlvZ5",⟨#[0,0,0,0,0,0,590987499929,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26egtovZmp17ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40wtZbrtyg11YWpfdlvZ56xtZbrtyg17ZWpfdlvZ5",⟨#[590987499929,-2199023255552,0,0,0,0,-590987499930,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40egtovZmp11ZWpfdlvZ56dgtovZmp17YWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29wtZbrtyg1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,590987499929,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29egtovZmp1AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40wtZbrtyg11YWpfdlvZ59xtZbrtyg1AZWpfdlvZ5",⟨#[590987499929,-2199023255552,0,0,0,0,0,0,0,-590987499930,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40egtovZmp11ZWpfdlvZ59dgtovZmp1AYWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21wtZbrtyg12YWpfdlvZ5",⟨#[0,590987499929,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21egtovZmp12ZWpfdlvZ5",⟨#[0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30YofyokvD1cayumykW32ZWpfdlvZ5",⟨#[190593468727,-1300172499846,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval6 : Band :=
  ⟨⟨6,by decide⟩,"a4xCh1c3D",129,400,43,100,
   [("20dgtovZmp11YWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20XkWlZwrb21ZWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26dgtovZmp17YWpfdlvZ5",⟨#[0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26XkWlZwrb27ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40dgtovZmp11YWpfdlvZ56egtovZmp17ZWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ56WkWlZwrb27YWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29dgtovZmp1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29XkWlZwrb2AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40dgtovZmp11YWpfdlvZ59egtovZmp1AZWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ59WkWlZwrb2AYWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21dgtovZmp12YWpfdlvZ5",⟨#[0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21XkWlZwrb22ZWpfdlvZ5",⟨#[0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30saseibaM1fvuZVWew32ZWpfdlvZ5",⟨#[304949549963,-1654764999803,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval8 : Band :=
  ⟨⟨8,by decide⟩,"h1j6h1c3D",43,200,43,100,
   [("20kclsmigY11YWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20XkWlZwrb21ZWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26kclsmigY17YWpfdlvZ5",⟨#[0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26XkWlZwrb27ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ56lclsmigY17ZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ56WkWlZwrb27YWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29kclsmigY1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29XkWlZwrb2AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ59lclsmigY1AZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ59WkWlZwrb2AYWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21kclsmigY12YWpfdlvZ5",⟨#[0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21XkWlZwrb22ZWpfdlvZ5",⟨#[0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30uYawdZtE1ormdreYf32ZWpfdlvZ5",⟨#[203299699975,-1418369999832,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval10 : Band :=
  ⟨⟨10,by decide⟩,"h1j6a4xCD",43,200,129,400,
   [("20kclsmigY11YWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20egtovZmp11ZWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26kclsmigY17YWpfdlvZ5",⟨#[0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26egtovZmp17ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ56lclsmigY17ZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40egtovZmp11ZWpfdlvZ56dgtovZmp17YWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29kclsmigY1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,472789999943,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29egtovZmp1AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40kclsmigY11YWpfdlvZ59lclsmigY1AZWpfdlvZ5",⟨#[472789999943,-2199023255552,0,0,0,0,0,0,0,-472789999944,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40egtovZmp11ZWpfdlvZ59dgtovZmp1AYWpfdlvZ5",⟨#[-709184999916,2199023255552,0,0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21kclsmigY12YWpfdlvZ5",⟨#[0,472789999943,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21egtovZmp12ZWpfdlvZ5",⟨#[0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30vXwZrnXB1vnehinxs22ZWpfdlvZ5",⟨#[152474774981,-1181974999860,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval11 : Band :=
  ⟨⟨11,by decide⟩,"a4xCr9uPD",129,400,301,800,
   [("20dgtovZmp11YWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20qxhXVlZy11ZWpfdlvZ5",⟨#[-827382499902,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26dgtovZmp17YWpfdlvZ5",⟨#[0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26qxhXVlZy17ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-827382499902,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40dgtovZmp11YWpfdlvZ56egtovZmp17ZWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40qxhXVlZy11ZWpfdlvZ56pxhXVlZy17YWpfdlvZ5",⟨#[-827382499902,2199023255552,0,0,0,0,827382499901,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29dgtovZmp1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,709184999915,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29qxhXVlZy1AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-827382499902,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40dgtovZmp11YWpfdlvZ59egtovZmp1AZWpfdlvZ5",⟨#[709184999915,-2199023255552,0,0,0,0,0,0,0,-709184999916,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40qxhXVlZy11ZWpfdlvZ59pxhXVlZy1AYWpfdlvZ5",⟨#[-827382499902,2199023255552,0,0,0,0,0,0,0,827382499901,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21dgtovZmp12YWpfdlvZ5",⟨#[0,709184999915,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21qxhXVlZy12ZWpfdlvZ5",⟨#[0,-827382499902,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30mpdlkehJ1ydbrvpqn32ZWpfdlvZ5",⟨#[266830856218,-1536567499817,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def interval12 : Band :=
  ⟨⟨12,by decide⟩,"r9uPh1c3D",301,800,43,100,
   [("20pxhXVlZy11YWpfdlvZ5",⟨#[827382499901,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("20XkWlZwrb21ZWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26pxhXVlZy17YWpfdlvZ5",⟨#[0,0,0,0,0,0,827382499901,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("26XkWlZwrb27ZWpfdlvZ5",⟨#[0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40pxhXVlZy11YWpfdlvZ56qxhXVlZy17ZWpfdlvZ5",⟨#[827382499901,-2199023255552,0,0,0,0,-827382499902,2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ56WkWlZwrb27YWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("29pxhXVlZy1AYWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,827382499901,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("29XkWlZwrb2AZWpfdlvZ5",⟨#[0,0,0,0,0,0,0,0,0,-945579999888,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40pxhXVlZy11YWpfdlvZ59qxhXVlZy1AZWpfdlvZ5",⟨#[827382499901,-2199023255552,0,0,0,0,0,0,0,-827382499902,2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("40XkWlZwrb21ZWpfdlvZ59WkWlZwrb2AYWpfdlvZ5",⟨#[-945579999888,2199023255552,0,0,0,0,0,0,0,945579999887,-2199023255552,0,0,0,0,0,0,0,0],by decide⟩),
    ("21pxhXVlZy12YWpfdlvZ5",⟨#[0,827382499901,-2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("21XkWlZwrb22ZWpfdlvZ5",⟨#[0,-945579999888,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩),
    ("30rbWWVsvP1rhjnZhwZ42ZWpfdlvZ5",⟨#[355774474957,-1772962499789,2199023255552,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],by decide⟩)]⟩

def bandPrefix : List Band := [interval0,interval1,interval2,interval3,interval4,interval5,interval6,interval7,interval8,interval9,interval10,interval11,interval12,interval13,interval14,interval15,interval16]
def countText := "a2"

def fragments (b : Band) := b.rawHeader :: b.extra.map Prod.fst
def blocks := countText :: bandPrefix.flatMap fragments

theorem countOK : unpack countText.toList 0 1 = some [67] ∧ bandPrefix.length = 17 :=
  by decide +kernel

theorem bandOK : bandPrefix.all Band.ok = true := by decide +kernel

theorem boundaries :
    unpack (blocks.flatMap String.toList) 0 1 = some (blocks.flatMap rowWords) ∧
    ∀ b ∈ bandPrefix, ∀ x ∈ b.extra, framed x.1 = true := by
  have h : blocks.all (fun s => (unpack s.toList 0 1).isSome) = true := by decide +kernel
  have k : bandPrefix.all (fun b => b.extra.all fun x => framed x.1) = true := by decide +kernel
  refine ⟨unpack_blocks id rowWords blocks ?_,?_⟩
  · intro s m
    have v : (unpack s.toList 0 1).isSome = true := List.all_eq_true.mp h s m
    cases e : unpack s.toList 0 1 <;> simp [e,rowWords] at v ⊢
  · simpa only [List.all_eq_true] using k

theorem matrixPosition {m b} (h : Located bank m b) : bandPrefix[m.val]? = some b := by
  have q : bank.bands.all (fun t => decide (bandPrefix[t.id.val]? = some t)) = true := by
    decide +kernel
  have mem : b ∈ bank.bands := List.mem_of_find?_eq_some h.1
  rw [← h.2.1]
  exact of_decide_eq_true (List.all_eq_true.mp q b mem)

#print axioms countOK
#print axioms bandOK
#print axioms boundaries
#print axioms matrixPosition
end Theory01.Panel49
